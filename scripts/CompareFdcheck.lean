import Lean
import Mathlib
import LeanPool.RelationalDependencies.FastCheck

/-!
# Comparing `fdcheck` with the checks proved in Lean

    lake env lean --run scripts/CompareFdcheck.lean cases.jsonl

Each line of the file, written by `scripts/fdcheck_cases.py`, is a table with the answer of
`scripts/fdcheck.py`: `{"name": …, "rows": [[key, value], …], "offending": [key, …]}`, where the
offending keys are those the script found with more than one value. For each table this program
runs, on the same rows,

* `checkFast`, which must accept exactly when the script found no offending key
  (`checkFast_iff`);
* `check` on the rows of each key, which must fail exactly on the offending keys (`check_iff`);
* `check` on the whole table, when it has at most 400 rows, since it compares every pair.

The exit code is 0 when they all agree, 3 when one differs, 1 when a line cannot be read.
-/

open Lean LeanPool.RelationalDependencies

structure Case where
  name : String
  rows : List (String × String)
  offending : List String
  deriving FromJson

def Case.keys (c : Case) : List String :=
  (c.rows.foldl (fun s r ↦ s.insert r.1) (∅ : Std.HashSet String)).toList

/-- The rows of each key, in the order of the table. -/
def Case.groups (c : Case) : Std.HashMap String (List (String × String)) :=
  c.rows.foldr (fun r m ↦ m.insert r.1 (r :: m.getD r.1 [])) ∅

/-- The disagreements between the script and the Lean checks on one table. -/
def Case.disagreements (c : Case) : List String := Id.run do
  let mut out := []
  let passed := c.offending.isEmpty
  if checkFast c.rows != passed then
    out := s!"checkFast says {checkFast c.rows}, fdcheck says {passed}" :: out
  if c.rows.length ≤ 400 && check c.rows != passed then
    out := s!"check says {check c.rows}, fdcheck says {passed}" :: out
  let offending := Std.HashSet.ofList c.offending
  let groups := c.groups
  for k in c.keys do
    let ok := check (groups.getD k [])
    if ok == offending.contains k then
      out := s!"key {repr k}: check says {ok}, fdcheck says {!offending.contains k}" :: out
  for k in c.offending do
    unless groups.contains k do
      out := s!"key {repr k} is reported by fdcheck but is not in the table" :: out
  return out.reverse

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "usage: CompareFdcheck.lean cases.jsonl"
  let mut tables := 0
  let mut rows := 0
  let mut failing := 0
  let mut wrong := 0
  for line in ← IO.FS.lines path do
    let c ← IO.ofExcept (Json.parse line >>= fromJson? (α := Case))
    tables := tables + 1
    rows := rows + c.rows.length
    unless c.offending.isEmpty do failing := failing + 1
    let bad := c.disagreements
    unless bad.isEmpty do
      wrong := wrong + 1
      IO.eprintln s!"{c.name}: {"; ".intercalate (bad.take 5)}"
  if tables == 0 then throw <| IO.userError "no table in the file"
  IO.println s!"{tables} tables, {rows} rows, {failing} where the dependency fails: \
    {wrong} disagreement(s)"
  return if wrong == 0 then 0 else 3
