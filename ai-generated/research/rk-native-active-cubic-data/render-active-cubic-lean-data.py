#!/usr/bin/env python3
"""Print the Lean data module from the independent exact coefficient receipt."""
import json
import sys
from pathlib import Path

d = json.loads(Path(sys.argv[1]).read_text())

def lean(data, fin_depth: int = 0, joined: str = ", ") -> str:
    if isinstance(data, int):
        return str(data)
    if fin_depth:
        return "![" + joined.join(lean(entry, fin_depth-1) for entry in data) + "]"
    return "[" + joined.join(lean(entry) for entry in data) + "]"

print("""module

public import RKIntegerBivariateTape
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # Exact coefficient data for the active-origin cubic quotient -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.ActiveCubic

open RKResearch.Certified.Arithmetic
""")
for decl, field, typ, depth in [
    ("headScale","head_scale","ℤ",0),
    ("dormantScale","dormant_scale","ℤ",0),
    ("headMatrix","head_matrix","Fin 5 → Fin 4 → IntegerTape.Tape",2),
    ("dormantMatrix","dormant_matrix","Fin 5 → Fin 3 → IntegerBivariateTape.Tape",2),
    ("headRows","head_rows","Fin 2 → Fin 4 → Fin 5",2),
    ("innerRows","inner_rows","Fin 5 → Fin 3 → Fin 5",2),
    ("headDets","head_dets","Fin 2 → IntegerTape.Tape",1),
    ("innerDets","inner_minors","Fin 5 → IntegerBivariateTape.Tape",1),
    ("outerReduced","outer_reduced","Fin 2 → IntegerTape.Tape",1),
]:
    print(f"def {decl} : {typ} :=\n  {lean(d[field],depth,',\n    ')}\n")
print("""def coefficientRows (i : Fin 5) (j : Fin 4) : IntegerTape.Tape :=
  ((innerDets i)[j.val]?).getD []
""")
for label, field in [("head","head_bezout"),("outer","outer_bezout")]:
    a,b,c = d[field]
    print(f"def {label}BezoutA : IntegerTape.Tape :=\n  {lean(a)}\n")
    print(f"def {label}BezoutB : IntegerTape.Tape :=\n  {lean(b)}\n")
    print(f"def {label}BezoutConstant : ℤ := {c}\n")
print("end RKResearch.Certified.Graded.ERK12.WidthEighteen.ActiveCubic")
