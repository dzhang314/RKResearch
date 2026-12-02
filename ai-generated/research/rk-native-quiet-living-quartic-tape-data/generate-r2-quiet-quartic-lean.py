#!/usr/bin/env python3
"""Emit compact native candidate sources from the sealed integer tapes."""
import json
from pathlib import Path
import argparse

ap=argparse.ArgumentParser()
ap.add_argument("--check",action="store_true")
ap.add_argument("--input",default="recovery-triples/erk12-cyclic-rank-two-quiet-living-quartic-fraction-free/certificate.json")
ap.add_argument("--output",default=".")
opt=ap.parse_args()
D=json.loads(Path(opt.input).read_text())
root=Path(opt.output)
N="RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic"
under="open RKResearch.Certified.Arithmetic"
def put(name,body):
    path=root/(name+".lean")
    if opt.check:
        assert path.read_text()==body,path
    else:
        path.write_text(body)

def hdr(imports, text):
    return "module\n\n"+"".join("public import "+m+"\n" for m in imports)+f"""
@[expose] public section

/-! # {text} -/
namespace {N}
{under}

"""
def footer(thms):
    return "".join(f"#print axioms {x}\n" for x in thms)+f"\nend {N}\n"

def audit(name, thms):
    body=f"module\nimport {name}\nopen {N}\n"
    for t in thms: body+=f"#check {t}\n#print axioms {t}\n"
    put("Audit"+name,body)

data="RKQuietLivingQuarticTapeData"
ret=hdr(["RKIntegerBivariateTape"],"Exact integer data for the quiet-living quartic scalar gate")
ids=["gateF","gateP","gateQ","fWeight1","pWeight1","fWeight2","qWeight2","norm1","norm2"]
bivariates=dict(zip(ids[:7], ["f","forward","backward","first_f","first_forward","second_f","second_backward"]))
univariates=dict(zip(ids[7:]+["bezoutL","bezoutR","endpointF","endpointP","endpointL","endpointR"],
                    ["first_norm","second_norm","norms_left","norms_right","one_f","one_forward","one_left","one_right"]))
for name,key in bivariates.items():
    ret+=f"def {name} : IntegerBivariateTape.Tape := "+json.dumps(D[key],separators=(",",":"))+"\n"
for name,key in univariates.items():
    ret+=f"def {name} : IntegerTape.Tape := "+json.dumps(D[key],separators=(",",":"))+"\n"
for name,key in [("bezoutUnit","unit"),("endpointUnit","one_unit")]:
    ret+=f"def {name} : ℤ := {D[key]}\n"
ret+="\n"+footer([])
put(data,ret)
audit(data,ids[0:3]+ids[7:9])

for step,coef,side,width in [(1,"pWeight1","gateP",10),(2,"qWeight2","gateQ",14)]:
    k=f"RKQuietLivingQuarticNorm{step}"
    r=hdr([data],f"Exact degree-forty bivariate identity {step}").replace(
        "\n@[expose]", "import Mathlib.Tactic.IntervalCases\n\n@[expose]", 1)
    thms=[f"norm{step}_identity",f"norm{step}_evaluation_zero"]
    r+=f"""open IntegerBivariateTape

private def combined : Tape := add (mul fWeight{step} gateF) (mul {coef} {side})

private def normalizedRows : Tape := combined.map IntegerTape.trim

private def expectedRows : Tape := norm{step} :: List.replicate {width-1} []

private theorem normalized_rows : normalizedRows=expectedRows := by
  have leftLength : normalizedRows.length={width} := by decide +kernel
  have rightLength : expectedRows.length={width} := by decide +kernel
  apply List.ext_getElem?
  intro j
  by_cases low : j<{width}
  · interval_cases j <;> decide +kernel
  · rw [List.getElem?_eq_none (leftLength.symm ▸ Nat.le_of_not_lt low),
      List.getElem?_eq_none (rightLength.symm ▸ Nat.le_of_not_lt low)]

theorem norm{step}_identity :
    trim (add (mul fWeight{step} gateF) (mul {coef} {side}))=trim [norm{step}] := by
  change trimRows normalizedRows=trim [norm{step}]
  rw [normalized_rows]
  decide +kernel

theorem norm{step}_evaluation_zero {{R : Type*}} [CommRing R] {{x y : R}}
    (f : evaluate x y gateF=0) (other : evaluate x y {side}=0) :
    IntegerTape.evaluate x norm{step}=0 := by
  have e := congrArg (evaluate x y) norm{step}_identity
  simpa only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_constant,f,other,mul_zero,add_zero] using e.symm

"""
    put(k,r+footer(thms))
    audit(k,thms)

k="RKQuietLivingQuarticNormBezout"
r=hdr([data,"Mathlib.Data.Int.Cast.Lemmas"],"Exact integer Bézout exits for the degree-forty and unit-clock alternatives")
r+="""open IntegerTape

private theorem no_common_of_exact_bezout {R : Type*} [CommRing R] [CharZero R]
    {f g a b : Tape} {c : ℤ} (nc : c≠0)
    (eq : trim (add (mul a f) (mul b g))=trim [c]) {x : R}
    (hf : evaluate x f=0) (hg : evaluate x g=0) : False := by
  have e := congrArg (evaluate x) eq
  have z : (c:R)=0 := by
    simpa only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_constant,hf,hg,mul_zero,add_zero] using e.symm
  exact Int.cast_ne_zero.mpr nc z

theorem norm_bezout_identity :
    trim (add (mul bezoutL norm1) (mul bezoutR norm2))=trim [bezoutUnit] := by decide +kernel

theorem norm_common_evaluation_false {R : Type*} [CommRing R] [CharZero R] {x : R}
    (f : evaluate x norm1=0) (g : evaluate x norm2=0) : False :=
  no_common_of_exact_bezout (by unfold bezoutUnit; decide) norm_bezout_identity f g

theorem unit_clock_tape_f :
    trim (IntegerBivariateTape.specializeYOne gateF)=trim endpointF := by decide

theorem unit_clock_tape_p :
    trim (IntegerBivariateTape.specializeYOne gateP)=trim endpointP := by decide

theorem endpoint_bezout_identity :
    trim (add (mul endpointL endpointF) (mul endpointR endpointP))=trim [endpointUnit] := by decide

theorem unit_clock_common_evaluation_false {R : Type*} [CommRing R] [CharZero R] {x : R}
    (f : IntegerBivariateTape.evaluate x 1 gateF=0)
    (g : IntegerBivariateTape.evaluate x 1 gateP=0) : False := by
  have ef := congrArg (evaluate x) unit_clock_tape_f
  have ep := congrArg (evaluate x) unit_clock_tape_p
  simp only [evaluate_trim,IntegerBivariateTape.evaluate_specializeYOne,f,g] at ef ep
  exact no_common_of_exact_bezout (by unfold endpointUnit; decide) endpoint_bezout_identity ef.symm ep.symm

"""
names=["norm_bezout_identity","norm_common_evaluation_false","unit_clock_tape_f",
       "unit_clock_tape_p","endpoint_bezout_identity","unit_clock_common_evaluation_false"]
put(k,r+footer(names))
audit(k,names)

k="RKQuietLivingQuarticArithmeticExit"
r=hdr(["RKQuietLivingQuarticNorm1","RKQuietLivingQuarticNorm2","RKQuietLivingQuarticNormBezout"],"Exact arithmetic excludes both normalized dormant quartic systems")
r+="""open IntegerBivariateTape

theorem nonunit_clock_common_evaluation_false {R : Type*} [CommRing R] [CharZero R] {x y : R}
    (f : evaluate x y gateF=0) (p : evaluate x y gateP=0)
    (q : evaluate x y gateQ=0) : False :=
  norm_common_evaluation_false (norm1_evaluation_zero f p) (norm2_evaluation_zero f q)

"""
put(k,r+footer(["nonunit_clock_common_evaluation_false"]))
audit(k,["nonunit_clock_common_evaluation_false"])
