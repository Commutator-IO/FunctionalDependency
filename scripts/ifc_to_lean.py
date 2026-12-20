#!/usr/bin/env python3
"""Write a Lean data module from an IFC file (ISO 10303-21 physical file, IFC2X3 or IFC4).

Usage:
    python3 -I scripts/ifc_to_lean.py NAME IFC OUT_LEAN [--line TEXT]...

NAME is the last component of the module, e.g. `RfemDemo` for
`FunctionalDependency.Eurocode.Data.RfemDemo`. Each `--line` adds a line, verbatim, to the module
docstring (the source URL, its digest, the licence, the regeneration command); an empty one starts
a new paragraph.

The STEP text is parsed directly (standard library only; no IFC toolkit). What is read:

* the materials (`IfcMaterial`), in file order: name, the `IfcMaterialProperties` attached to
  each (property name and value as written), and the Young modulus in pascals when it is a whole
  number of pascals;
* the profiles (every `IfcProfileDef` subtype that a material profile or a swept solid uses), in
  file order: entity type, name, dimensions in micrometres, and the `CrossSectionArea` of its
  `IfcProfileProperties` in square millimetres when that is a whole number of them. The
  dimensions are the profile's numeric attributes after `Position`, in schema order, trailing
  optional attributes left out (`$`); an absent or non-numeric value inside the list (the token
  `nan.`, which is not a STEP real) is `none`. An `IfcArbitraryClosedProfileDef` gives instead the
  coordinates of the points of its outer polyline, in order;
* the material profiles (`IfcMaterialProfile`), as pairs (material, profile) of indices;
* the bars: every `IfcBeam`, `IfcColumn`, `IfcMember` (and their `StandardCase`s) associated by
  `IfcRelAssociatesMaterial` with an `IfcMaterialProfileSetUsage` or `IfcMaterialProfileSet` of a
  single material profile, with GlobalId, entity type, Name, Description, the index of the
  material profile, and the index of the profile swept by its body representation
  (`IfcExtrudedAreaSolid`), if any;
* the other products associated directly with an `IfcMaterial`.

Lengths are converted from the project's length unit (metre or millimetre) to micrometres and
areas to square millimetres, exactly (decimal arithmetic); the script fails on a value that is not
a whole number of micrometres. Fails as well on any construct it does not read (a profile set of
several profiles, a bar without a material profile), so that the output is the whole of what the
file says about the bars.
"""
import argparse
import re
import textwrap
from decimal import Decimal

BAR_TYPES = {"IFCBEAM", "IFCBEAMSTANDARDCASE", "IFCCOLUMN", "IFCCOLUMNSTANDARDCASE",
             "IFCMEMBER", "IFCMEMBERSTANDARDCASE"}
CAMEL = {
    "IFCBEAM": "IfcBeam", "IFCBEAMSTANDARDCASE": "IfcBeamStandardCase",
    "IFCCOLUMN": "IfcColumn", "IFCCOLUMNSTANDARDCASE": "IfcColumnStandardCase",
    "IFCMEMBER": "IfcMember", "IFCMEMBERSTANDARDCASE": "IfcMemberStandardCase",
    "IFCBUILDINGELEMENTPROXY": "IfcBuildingElementProxy", "IFCSLAB": "IfcSlab",
    "IFCWALL": "IfcWall", "IFCPLATE": "IfcPlate", "IFCFOOTING": "IfcFooting",
    "IFCISHAPEPROFILEDEF": "IfcIShapeProfileDef", "IFCUSHAPEPROFILEDEF": "IfcUShapeProfileDef",
    "IFCLSHAPEPROFILEDEF": "IfcLShapeProfileDef", "IFCTSHAPEPROFILEDEF": "IfcTShapeProfileDef",
    "IFCCSHAPEPROFILEDEF": "IfcCShapeProfileDef", "IFCZSHAPEPROFILEDEF": "IfcZShapeProfileDef",
    "IFCRECTANGLEPROFILEDEF": "IfcRectangleProfileDef",
    "IFCRECTANGLEHOLLOWPROFILEDEF": "IfcRectangleHollowProfileDef",
    "IFCCIRCLEPROFILEDEF": "IfcCircleProfileDef",
    "IFCCIRCLEHOLLOWPROFILEDEF": "IfcCircleHollowProfileDef",
    "IFCARBITRARYCLOSEDPROFILEDEF": "IfcArbitraryClosedProfileDef",
    "IFCARBITRARYPROFILEDEFWITHVOIDS": "IfcArbitraryProfileDefWithVoids",
}


class Ref(int):
    """An instance name `#n`."""


class Enum(str):
    """An enumeration value `.X.`."""


class Typed:
    """A typed value `IFCAREAMEASURE(0.25)`, kept with its raw text."""

    def __init__(self, name, args, raw):
        self.name, self.args, self.raw = name, args, raw


class Bad(str):
    """A token that is not a STEP value (for instance `nan.`), kept as written."""


def decode_string(s):
    """Decode the STEP escapes `''`, `\\X2\\…\\X0\\` and `\\X\\hh` of a string's contents."""
    s = s.replace("''", "'")

    def x2(m):
        h = m.group(1)
        return "".join(chr(int(h[i:i + 4], 16)) for i in range(0, len(h), 4))
    s = re.sub(r"\\X2\\([0-9A-Fa-f]*)\\X0\\", x2, s)
    s = re.sub(r"\\X\\([0-9A-Fa-f]{2})", lambda m: chr(int(m.group(1), 16)), s)
    return s.replace("\\\\", "\\")


def parse_args(text, i):
    """Parse a parenthesised list starting at `text[i] == '('`; return (values, next index)."""
    assert text[i] == "("
    i += 1
    out = []
    while True:
        while text[i] in " \r\n\t":
            i += 1
        c = text[i]
        if c == ")":
            return out, i + 1
        if c == ",":
            i += 1
            continue
        if c == "'":
            j = i + 1
            while True:
                if text[j] == "'" and text[j + 1] == "'":
                    j += 2
                elif text[j] == "'":
                    break
                else:
                    j += 1
            out.append(decode_string(text[i + 1:j]))
            i = j + 1
        elif c == "(":
            v, i = parse_args(text, i)
            out.append(v)
        elif c == "#":
            m = re.compile(r"#(\d+)").match(text, i)
            out.append(Ref(int(m.group(1))))
            i = m.end()
        elif c == "$":
            out.append(None)
            i += 1
        elif c == "*":
            out.append("*")
            i += 1
        elif c == "." and re.compile(r"\.[A-Z_][A-Z0-9_]*\.").match(text, i):
            m = re.compile(r"\.([A-Z_][A-Z0-9_]*)\.").match(text, i)
            out.append(Enum(m.group(1)))
            i = m.end()
        elif re.compile(r"[A-Za-z_]").match(text, i):
            m = re.compile(r"[A-Za-z_][A-Za-z0-9_]*").match(text, i)
            name = m.group(0)
            if name.upper() in ("NAN", "INF") or not text[m.end():].lstrip().startswith("("):
                j = m.end()
                while text[j] not in ",)":
                    j += 1
                out.append(Bad(text[i:j].strip()))
                i = j
            else:
                start = i
                v, i = parse_args(text, m.end())
                out.append(Typed(name.upper(), v, text[start:i]))
        else:
            m = re.compile(r"[-+]?(\d+\.?\d*(E[-+]?\d+)?|\.\d+(E[-+]?\d+)?)", re.I).match(text, i)
            if m and m.end() > i:
                out.append(Decimal(m.group(0)))
                i = m.end()
            else:
                j = i
                while text[j] not in ",)":
                    j += 1
                out.append(Bad(text[i:j].strip()))
                i = j


def read_step(path):
    with open(path, encoding="utf-8", errors="strict") as f:
        text = f.read()
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    data = text[text.index("DATA;") + 5:text.rindex("ENDSEC;")]
    header = text[:text.index("DATA;")]
    schema = re.search(r"FILE_SCHEMA\s*\(\s*\(\s*'([^']*)'", header).group(1)
    ents = {}
    for m in re.finditer(r"#(\d+)\s*=\s*([A-Z0-9_]+)\s*\(", data):
        args, _ = parse_args(data, m.end() - 1)
        ents[int(m.group(1))] = (m.group(2).upper(), args)
    return schema, ents


def length_scale(ents):
    """Micrometres per project length unit."""
    for t, a in ents.values():
        if t == "IFCSIUNIT" and a[1] == "LENGTHUNIT":
            prefix = a[2]
            if a[3] != "METRE" or prefix not in (None, "MILLI"):
                raise SystemExit("unsupported length unit %r" % (a,))
            return Decimal(1000000) if prefix is None else Decimal(1000)
    raise SystemExit("no length unit")


def exact(v, scale, what):
    x = v * scale
    if x != x.to_integral_value():
        raise SystemExit("%s: %s is not a whole number after scaling" % (what, v))
    return int(x)


def lean_str(s):
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ord(ch) < 0x20 or ord(ch) == 0x7F:
            out.append("\\x%02x" % ord(ch))
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def lean_opt(x):
    return "none" if x is None else "some %d" % x if x >= 0 else "some (%d)" % x


def read_model(path, issues=None):
    """Read an IFC file into (schema, materials, profiles, material_profiles, bars, others), the
    lists described in the module docstring. Also used by `scripts/fdcheck.py`.

    With `issues` a list, the constructs that this script refuses on the bars (a bar without a
    single material profile, an unread material association, two associations, several swept
    solids) are appended to it as dicts and the element is left out, instead of failing."""

    def refuse(msg, **kw):
        if issues is None:
            raise SystemExit(msg)
        issues.append(dict(kw, message=msg))

    def scaled(v, scale, what):
        # Exact for the Lean data; for a check (`issues` given) a value need not be a whole
        # number of micrometres or square millimetres.
        return exact(v, scale, what) if issues is None else v * scale

    schema, ents = read_step(path)
    um = length_scale(ents)

    # Materials and their properties.
    mat_ids = sorted(i for i, (t, _) in ents.items() if t == "IFCMATERIAL")
    mat_ix = {i: k for k, i in enumerate(mat_ids)}
    props = {i: [] for i in mat_ids}
    for t, args in (ents[i] for i in sorted(ents)):
        if t == "IFCMATERIALPROPERTIES":
            for r in args[2]:
                pt, pa = ents[r]
                if pt != "IFCPROPERTYSINGLEVALUE":
                    raise SystemExit("unread material property %r" % (pt,))
                v = pa[2]
                props[args[3]].append((pa[0], v))
    materials = []
    for i in mat_ids:
        young = None
        plist = []
        for n, v in props[i]:
            if isinstance(v, Typed) and len(v.args) == 1 and isinstance(v.args[0], Decimal):
                raw = re.search(r"\((.*)\)", v.raw).group(1)
                plist.append((n, raw))
                if n == "Young modulus" and v.args[0] == v.args[0].to_integral_value():
                    young = int(v.args[0])
            else:
                plist.append((n, str(v)))
        materials.append((ents[i][1][0], young, plist))

    # Profile properties: area per profile.
    area_of = {}
    for t, args in ents.values():
        if t == "IFCPROFILEPROPERTIES":
            for r in args[2]:
                pt, pa = ents[r]
                if pt == "IFCPROPERTYSINGLEVALUE" and pa[0] == "CrossSectionArea":
                    area_of[args[3]] = scaled(pa[2].args[0], (um / 1000) ** 2, "area")

    # Material profiles, and the profiles they or swept solids use.
    mp_ids = sorted(i for i, (t, _) in ents.items() if t == "IFCMATERIALPROFILE")
    mp_ix = {i: k for k, i in enumerate(mp_ids)}
    used = {ents[i][1][3] for i in mp_ids}
    used |= {a2[0] for t, a2 in ents.values() if t == "IFCEXTRUDEDAREASOLID"}
    prof_ids = sorted(used)
    prof_ix = {i: k for k, i in enumerate(prof_ids)}
    profiles = []
    for i in prof_ids:
        t, args = ents[i]
        if t in ("IFCARBITRARYCLOSEDPROFILEDEF", "IFCARBITRARYPROFILEDEFWITHVOIDS"):
            ct, ca = ents[args[2]]
            if ct != "IFCPOLYLINE":
                refuse("unread outer curve %r" % ct, kind="unread outline", profile=args[1])
                dims = []
            else:
                dims = [scaled(c, um, "point") for p in ca[0] for c in ents[p][1][0]]
        else:
            vals = list(args[3:])
            while vals and vals[-1] is None:
                vals.pop()
            dims = [scaled(v, um, "dimension") if isinstance(v, Decimal) else None for v in vals]
        profiles.append((CAMEL.get(t, t), args[1], dims, area_of.get(i)))
    material_profiles = [(mat_ix[ents[i][1][2]], prof_ix[ents[i][1][3]]) for i in mp_ids]

    # Body profile of a product: the swept area of an extruded solid of its representation.
    def body_profile(rep):
        if rep is None:
            return None
        found = []

        def walk(items):
            for item in items:
                if ents[item][0] == "IFCEXTRUDEDAREASOLID":
                    found.append(ents[item][1][0])
                elif ents[item][0] == "IFCMAPPEDITEM":  # a shared representation, e.g. Revit's
                    walk(ents[ents[ents[item][1][0]][1][1]][1][3])

        for r in ents[rep][1][2]:
            walk(ents[r][1][3])
        if len(found) > 1:
            refuse("several swept solids on %r" % rep, kind="several swept solids")
            return None
        return prof_ix[found[0]] if found else None

    bars, others = [], []
    assoc = {}
    for t, args in (ents[i] for i in sorted(ents)):
        if t == "IFCRELASSOCIATESMATERIAL":
            for o in args[4]:
                if o in assoc:
                    refuse("two material associations on #%d" % o, kind="two associations")
                    continue
                assoc[o] = args[5]
    for i in sorted(ents):
        t, args = ents[i]
        if t not in BAR_TYPES and i not in assoc:
            continue
        if not (isinstance(args[0], str) and len(args[0]) == 22):
            continue
        m = assoc.get(i)
        mt = ents[m][0] if m is not None else None
        if mt == "IFCMATERIALPROFILESETUSAGE":
            m = ents[m][1][0]
            mt = ents[m][0]
        if mt == "IFCMATERIALPROFILESET":
            mps = ents[m][1][2]
            if len(mps) != 1:
                refuse("profile set of %d profiles on #%d" % (len(mps), i),
                       kind="several profiles", element=args[0], entity=CAMEL.get(t, t))
                continue
            bars.append((args[0], CAMEL.get(t, t), args[2] or "", args[3] or "", mp_ix[mps[0]],
                         body_profile(args[6])))
        elif t in BAR_TYPES:
            refuse("bar #%d without a material profile" % i, kind="bar without profile",
                   element=args[0], entity=CAMEL.get(t, t), name=args[2] or "",
                   material=mat_ix[m] if mt == "IFCMATERIAL" else None, association=mt,
                   body=body_profile(args[6]))
        elif mt == "IFCMATERIAL":
            others.append((args[0], CAMEL.get(t, t), args[2] or "", mat_ix[m]))
        else:
            refuse("unread material association %r on #%d" % (mt, i), kind="other association",
                   element=args[0], entity=CAMEL.get(t, t), association=mt)
    return schema, materials, profiles, material_profiles, bars, others


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("ifc")
    ap.add_argument("out")
    ap.add_argument("--line", action="append", default=[])
    a = ap.parse_args()
    schema, materials, profiles, material_profiles, bars, others = read_model(a.ifc)

    w = []

    def para(text):
        return textwrap.fill(text, width=100, break_long_words=False, break_on_hyphens=False)

    w.append("/-\nCopyright (c) 2026 Michel Hua. All rights reserved.\n"
             "Released under Apache 2.0 license as described in the file LICENSE.\n"
             "Authors: Michel Hua\n-/\nmodule\n\npublic import Mathlib\n\n")
    w.append("/-!\n# IFC data: %s\n\n" % a.name)
    w.append(para("Generated by `scripts/ifc_to_lean.py`; do not edit by hand. GlobalIds and "
                  "property values are kept whole, one entry per line, hence no line-length "
                  "linter after this docstring.") + "\n\n")
    w.append(para("Schema %s. Units: lengths in micrometres, areas in square millimetres, the "
                  "Young modulus in pascals; other property values as the file writes them, in "
                  "the file's SI units." % schema) + "\n\n")
    for line in a.line:
        if len(line) > 100:
            raise SystemExit("--line longer than 100 characters: %r" % line)
    w.append("".join(line + "\n" for line in a.line) + "\n")
    w.append(para("Counts as generated: %d materials, %d profiles, %d material profiles, %d bars, "
                  "%d other product(s) with a material." % (len(materials), len(profiles),
                                                             len(material_profiles), len(bars),
                                                             len(others))) + "\n-/\n\n")
    w.append("set_option linter.style.longLine false\n\n")
    w.append("@[expose] public section\n\nnamespace FunctionalDependency.Eurocode.Data.%s\n" % a.name)

    w.append("\n/-- The materials, in file order: name, Young modulus in pascals (when the file "
             "gives it\nas a whole number), and every material property as written. -/\n")
    w.append("def materials : List (String × Option ℕ × List (String × String)) := [\n")
    rows = []
    for n, y, pl in materials:
        ps = ",\n".join("      (%s, %s)" % (lean_str(k), lean_str(v)) for k, v in pl)
        rows.append("  (%s, %s, [\n%s])" % (lean_str(n), lean_opt(y), ps))
    w.append(",\n".join(rows) + "]\n")

    w.append("\n/-- The profiles, in file order: entity type, name, dimensions in micrometres "
             "(`none`\nwhere the file has no number), cross-section area in square millimetres. "
             "-/\n")
    w.append("def profiles : List (String × String × List (Option ℤ) × Option ℕ) := [\n")
    w.append(",\n".join("  (%s, %s, [%s], %s)" % (lean_str(t), lean_str(n),
                                                   ", ".join(lean_opt(d) for d in ds),
                                                   lean_opt(ar))
                        for t, n, ds, ar in profiles) + "]\n")

    w.append("\n/-- The material profiles, in file order: index in `materials`, index in "
             "`profiles`. -/\n")
    w.append("def materialProfiles : List (ℕ × ℕ) := [\n")
    w.append(",\n".join("  (%d, %d)" % mp for mp in material_profiles) + "]\n")

    w.append("\nset_option maxRecDepth 10000 in")
    w.append("\n/-- The bars, in file order: GlobalId, entity type, Name, Description, index in\n"
             "`materialProfiles`, index in `profiles` of the profile swept by the body. -/\n")
    w.append("def bars : List (String × String × String × String × ℕ × Option ℕ) := [\n")
    w.append(",\n".join("  (%s, %s, %s, %s, %d, %s)" % (lean_str(g), lean_str(t), lean_str(n),
                                                         lean_str(d), k, lean_opt(b))
                        for g, t, n, d, k, b in bars) + "]\n")

    w.append("\n/-- The other products associated with a material, in file order: GlobalId, "
             "entity\ntype, Name, index in `materials`. -/\n")
    w.append("def others : List (String × String × String × ℕ) := [\n")
    w.append(",\n".join("  (%s, %s, %s, %d)" % (lean_str(g), lean_str(t), lean_str(n), k)
                        for g, t, n, k in others) + "]\n")
    w.append("\nend FunctionalDependency.Eurocode.Data.%s\n" % a.name)
    with open(a.out, "w", encoding="utf-8") as f:
        f.write("".join(w))
    print(a.name, schema, "materials", len(materials), "profiles", len(profiles),
          "material profiles", len(material_profiles), "bars", len(bars), "others", len(others))
    for k, (t, n, ds, ar) in enumerate(profiles):
        print("  profile", k, t, n, ds, ar)
    for k, (n, y, pl) in enumerate(materials):
        print("  material", k, n, y, [p for p, _ in pl])


if __name__ == "__main__":
    main()
