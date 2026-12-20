#!/usr/bin/env python3
"""Write the tables and answers on which CI compares `fdcheck` with the checks proved in Lean.

Usage:
    python3 -I scripts/fdcheck_cases.py OUT.jsonl [--ifc Mymodel.ifc] [--corrupt]

The tables are: every table of at most 4 rows on two keys and two values; random tables that
`fdcheck` reads back from a CSV file, with quotes, commas, line breaks, accents and empty cells;
and every table on which `fdcheck` tests a dependency in the real files (the steel feed, the
SBOMs of `requests` and, with --ifc, Dlubal's model). `scripts/CompareFdcheck.lean` then runs the
Lean checks on the same rows. --corrupt reverses one answer, to test that the comparison sees it.
Standard library only; the random tables are the same at every run.
"""
import argparse
import csv
import itertools
import json
import os
import random
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import fdcheck  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CELLS = ["", " ", "a", "A", "a ", "é", "e\u0301", "S355", "S355J2", "355", "355.0", "a,b", 'a"b',
         "a\nb", "鋼", "\U0001f529"]


class Encoder:
    """Python values as strings, equal exactly when the values are. `fdcheck` compares values
    with Python's equality, for which 1 == 1.0; the first text met stands for all its equals."""

    def __init__(self):
        self.text, self.value = {}, {}

    def __call__(self, v):
        if v not in self.text:
            t = repr(v)
            if t in self.value:
                raise SystemExit("two different values are written %s" % t)
            self.text[v], self.value[t] = t, v
        return self.text[v]


def case(name, rows, offending):
    key, value = Encoder(), Encoder()
    return {"name": name, "rows": [[key(k), value(v)] for k, v in rows],
            "offending": [key(k) for k in offending]}


def small_tables():
    for n in range(5):
        for t in itertools.product(itertools.product("ab", "xy"), repeat=n):
            found = fdcheck.fd_violations(list(enumerate(t)), lambda r: r[0], lambda r: r[1])
            yield case("small %s" % (t,), t, [f["key"] for f in found])


def csv_tables(count, rng):
    """The rows come from here, the answer from `fdcheck` reading them in a CSV file."""
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "t.csv")
        for i in range(count):
            cells = rng.sample(CELLS, rng.randint(2, 8))
            rows = [[rng.choice(cells) for _ in range(4)] for _ in range(rng.randint(0, 25))]
            if i % 2:  # make the dependency hold, so that both answers are tested
                first = {}
                rows = [first.setdefault(tuple(r[:2]), r) for r in rows]
            with open(path, "w", newline="", encoding="utf-8") as f:
                csv.writer(f).writerows([["k1", "k2", "v1", "v2"], *rows])
            rep = fdcheck.Report()
            fdcheck.check_csv(path, ["k1", "k2"], ["v1", "v2"], rep)
            yield case("csv %d" % i, [(tuple(r[:2]), tuple(r[2:])) for r in rows],
                       [f["key"] for f in rep.checks[0]["findings"]])


def real_tables(ifc):
    """Run `fdcheck` on the real files and keep every table given to `fd_violations`."""
    kept, original = [], fdcheck.fd_violations

    def recording(rows, key, value):
        found = original(rows, key, value)
        kept.append(([(key(r), value(r)) for _, r in rows], [f["key"] for f in found]))
        return found

    def data(p):
        return os.path.join(ROOT, "data", p)

    fdcheck.fd_violations = recording
    try:
        runs = [("feed", lambda rep: fdcheck.check_csv(data("alkylation/feed.csv"), ["formula"],
                                                       ["component"], rep)),
                ("requests", lambda rep: fdcheck.check_sbom(
                    data("sbom/requests-2.34.2.spdx.json"),
                    data("sbom/requests-2.34.2.cdx.json"), rep))]
        if ifc:
            runs.append(("ifc", lambda rep: fdcheck.check_ifc(ifc, rep)))
        for name, f in runs:
            del kept[:]
            f(fdcheck.Report())
            if not kept:
                raise SystemExit("fdcheck tested no dependency on %s" % name)
            for i, (rows, offending) in enumerate(kept):
                yield case("%s %d" % (name, i), rows, offending)
    finally:
        fdcheck.fd_violations = original


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("out")
    ap.add_argument("--ifc")
    ap.add_argument("--corrupt", action="store_true")
    a = ap.parse_args()
    cases = [*small_tables(), *csv_tables(1000, random.Random(20261220)), *real_tables(a.ifc)]
    if a.corrupt:
        c = next(c for c in cases if c["offending"])
        c["offending"] = []
    with open(a.out, "w", encoding="utf-8") as f:
        for c in cases:
            f.write(json.dumps(c, ensure_ascii=False) + "\n")
    print("%d tables, %d where fdcheck finds the dependency broken"
          % (len(cases), sum(bool(c["offending"]) for c in cases)))


if __name__ == "__main__":
    main()
