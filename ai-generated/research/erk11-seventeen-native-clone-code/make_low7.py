#!/usr/bin/env python3
"""Select the two actual old input rows from the unchanged model source."""
from pathlib import Path
import ast

root=Path(__file__).resolve().parent
s=root.parent/"erk11-seventeen-double-real/model.py"
tree=ast.parse(s.read_text())
fn=next(x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name=="model")
aa=next(n.value for n in fn.body if isinstance(n,ast.Assign)
        and any(isinstance(t,ast.Name) and t.id=="aa" for t in n.targets))
assert isinstance(aa,ast.List) and len(aa.elts)==7

def op(e):
    if isinstance(e,ast.Name):
        return {"w":"w","Z":"(o.lit 0 1)","O":"(o.lit 1 1)"}[e.id]
    if isinstance(e,ast.Call):
        assert isinstance(e.func,ast.Name) and e.func.id=="Q" and not e.keywords
        a,b=([ast.literal_eval(z) for z in e.args]+[1])[:2]
        return f"(o.lit ({a}) {b})"
    if isinstance(e,ast.UnaryOp) and isinstance(e.op,ast.USub):
        return f"(o.neg {op(e.operand)})"
    assert isinstance(e,ast.BinOp),ast.dump(e)
    a=op(e.left)
    if isinstance(e.op,ast.Pow):
        n=ast.literal_eval(e.right);r="(o.lit 1 1)"
        for j in range(n):r=f"(o.mul {r} {a})"
        return r
    b=op(e.right)
    return "("+{ast.Add:"o.add",ast.Sub:"subR o",ast.Mult:"o.mul",ast.Div:"divR o"}[type(e.op)]+" "+a+" "+b+")"

print("""import ClockMeshCode

namespace ERKPhysical.ClockMesh
open Cards
set_option maxHeartbeats 0
set_option maxRecDepth 100000
""")
for i,tag in [(5,"baseSix"),(6,"baseSeven")]:
    vals=[op(e) for e in aa.elts[i].elts]
    vals+=["(o.lit 0 1)"]*(6-len(vals))
    print(f"def {tag} (o : Arithmetic α) (w : α) : Array α :=")
    print("  #["+ ",\n    ".join(vals)+"]\n")
print("""def literalOldSeven (j : Nat) : Ref :=
  let w := some wAddr
  let rawV := (baseSeven arRef w)[j]!
  let rawU := (baseSix arRef w)[j]!
  arRef.mul (some scaleAddr)
    (divR arRef (arRef.add rawV (arRef.mul (some mixAddr) rawU))
      (arRef.add (some oneAddr) (some mixAddr)))

theorem old7Weights :
    (List.range 6).all (fun j=>decide (literalOldSeven j = some (idsA[6]!)[j]!))=true :=
  by decide +kernel
#print axioms old7Weights
end ERKPhysical.ClockMesh
""")

