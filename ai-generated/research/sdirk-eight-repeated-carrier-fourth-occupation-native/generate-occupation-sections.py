"""Generate one degree-seven Lean check for each residue opening, and a small collector."""
import argparse
import json
from pathlib import Path
from hashlib import sha256

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--output",type=Path,required=True)
p.add_argument("--witness",type=Path,required=True)
a=p.parse_args()
raw=a.witness.read_bytes()
assert sha256(raw).hexdigest()=="c0019b839367161e339f8175a250fbeb933e36ff2b0f673c1f62ec074266c52a"
witness=json.loads(raw)
assert witness["prime"]==9437
a.output.mkdir(parents=True,exist_ok=True)
ns="RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied"
prefix="SDIRK8FourthOccupation"
def save(name, imports, body, tactics=()):
    header="module\n\n"+"".join(f"public import RKCert.ReviewedNative.{name}\n" for name in imports)
    header+="".join(f"import {t}\n" for t in tactics)
    source=header+f"\n@[expose] public section\n\nnamespace {ns}\n\n"+body+f"\nend {ns}\n"
    p=a.output/(name+".lean")
    p.write_text(source)
    print(sha256(source.encode()).hexdigest(),p.name)
def seq(x):return "["+",".join(str(z)for z in x)+"]"
mods=[];cases={}
for chart in witness["cases"]:
    j=chart["site"];sections=chart["sections"]
    assert [r["u"]for r in sections]==chart["roots"]
    cases[j]=([r["u"]for r in sections],chart["leading"])
    for r in sections:
        u=r["u"];decl=f"section{u}"; stem=prefix+f"Section{u}"
        imports=[prefix+"Local"]
        if u==8782:
            assert j==2
            imports=[prefix+"Pilot8782"]
            body=""
        else:
            body=f"""def {decl} : SectionData :=
  ⟨{u},{r["leading"]},{seq(r["opener"])},{seq(r["inverse"])}⟩

set_option maxRecDepth 2048 in
theorem {decl}_forward_inverse : small {decl} (invExpr {decl} false {j})=[1] := by
  decide

"""
        body+=f"""theorem {decl}_checked :
    (carrierPolynomial.map (sectionAt {decl}.opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt {decl}.opening))
        ((clockPolynomial false {j}).map (sectionAt {decl}.opening)) :=
  section_checked {decl} false {j} (by decide) (by decide) (by decide) {decl}_forward_inverse
"""
        save(stem,imports,body);mods.append(stem)
body="""open RegularClock.FrontClock
open Polynomial IntegerPolyRootReplay

local instance : Fact (Nat.Prime 9437) := ⟨prime⟩

"""
for j,r in cases.items():
    rows,lc=r;n=len(rows)
    members=",".join(f"section{q}"for q in rows)
    body+=f"""def rows{j} : Fin {n}→SectionData := ![{members}]

private theorem site{j}_unoccupied {{K : Type*}} [Field K] [CharZero K] (g u : K)
    (pole0 : openingPole u {j}=0) (D0 : Split337.carrier g u=0) :
    rawFourthClockRow false g u u (1+({j}:K)*u)≠0 := by
  suffices h : rawFourthClockRow false g u u (1+(({j}:Fin 3).val:K)*u)≠0 by simpa using h
  refine reject_site_of_sections ({j}:Fin 3) false rows{j} {lc}
    (by decide) (by decide) (by decide) (by decide) ?_ g u pole0 D0
  intro i
  fin_cases i
"""
    body+="".join(f"  · exact section{q}_checked\n" for q in rows)+"\n"
body+="""
theorem shared_raw_unoccupied {K : Type*} [Field K] [CharZero K] (rev : Bool) (j : Fin 3) (g u : K)
    (pole0 : openingPole u j=0) (D0 : Split337.carrier g u=0) :
    rawFourthClockRow rev g u u (1+(j.val:K)*u)≠0 := by
  have front : rawFourthClockRow false g u u (1+(j.val:K)*u)≠0 := by
    fin_cases j
    · simpa using site0_unoccupied g u pole0 D0
    · simpa using site1_unoccupied g u pole0 D0
    · simpa using site2_unoccupied g u pole0 D0
  cases rev
  · exact front
  · rw [shared_raw_reverse]
    exact front
"""
save(prefix+"AllSections",[prefix+"Reject",prefix+"Symmetry"]+mods,body,("Mathlib.Algebra.Field.ZMod","Mathlib.Tactic.FinCases"))
