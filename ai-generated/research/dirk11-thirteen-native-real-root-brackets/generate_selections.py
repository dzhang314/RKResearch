"""Emit the small typed bridge from the checked sign groups to root existence."""
from pathlib import Path
here=Path(__file__).resolve().parent

L=["""module

public import RKCert.ReviewedNative.DIRK11RealRootBracketData

@[expose] public section
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix
open Set
open scoped Polynomial
set_option maxRecDepth 6000

noncomputable def QZ (z : ℝ) := Q ⟨z,0,0,0,0,0⟩
noncomputable def PZA (z a : ℝ) := P ⟨z,a,0,0,0,0⟩
noncomputable def FZAP (z a p : ℝ) := F ⟨z,a,p,0,0,0⟩
"""]
for mode in ('Full','Left','Right'):
    for i,k in enumerate('ZAPR'):
        L.append(f'def {mode}{k} : Box := {mode}QSlope.b{i}')
for k,rg in zip('QPF',['v69 v70 v71 v72 v16','v81 v90 v97 v16 v4','v164 v165 v166 v167 v4']):
    j='QPF'.index(k)+1
    keys=list('zapr')
    caps=list('ZAPR')
    modes=['Full','Left','Right']
    form=['QZ','PZA','FZAP'][j-1]
    name=''.join(caps[:j])
    active=' '.join(keys[:j])
    scalar='('+active+' : ℝ)'
    reg=' '.join(f'({t} m)' for t in rg.split())
    for g in modes:
        B=f'{g}{caps[j]}'
        para=' '.join(f'(h{x} : {g}{c}.covers {x})' for x,c in zip(keys[:j],caps[:j]))
        args=', '.join(keys[:j]+[f'{g}{ck}.lowerPoint' for ck in caps[j:]])
        lo=', '.join(f'h{x}' for x in keys[:j])
        cover=[f'({g}{c}.lower_covers (by decide +kernel))' for c in caps[j:]]
        ds=', '.join([f'h{x}' for x in keys[:j]]+cover)
        signcomb='mul_neg_of_pos_of_neg' if k=='P' else 'mul_neg_of_neg_of_pos'
        sgn='ne' if k=='P' else "ne'"
        h=f"""theorem {g}{k}Root {scalar} {para} :
    ∃! x : Icc {B}.lowerPoint {B}.upperPoint, ({form} {active}).eval (x:ℝ)=0 := by
  let m : Inputs := ⟨{args}, {B}.lowerPoint,{B}.lowerPoint⟩
  change ∃! x : Icc {B}.lowerPoint {B}.upperPoint, ({k} m).eval (x:ℝ)=0
  unfold {k}
  apply quartic_root_in_box {reg} {B} (by decide +kernel)
  · have left := {g}{k}Low.sign (x:=m)
      ⟨{ds}, ({g}{k}Low.b754.lower_covers (by decide +kernel)), ({B}.lower_covers (by decide +kernel))⟩
    have right := {g}{k}High.sign (x:=⟨{args}, {B}.upperPoint,{B}.lowerPoint⟩)
      ⟨{ds}, ({g}{k}High.b754.upper_covers (by decide +kernel)), ({B}.lower_covers (by decide +kernel))⟩
    exact {signcomb} left right
  · intro u v hu hv
    exact ({g}{k}Slope.sign (x:=⟨{args},u,v⟩) ⟨{ds},hu,hv⟩).{sgn}
"""
        L.append(h)
    a=' '.join(keys[:j]+['w'])
    B=f'Full{caps[j]}'
    args=', '.join([f'{x} i' for x in keys[:j]]+[f'Full{c}.lowerPoint' for c in caps[j:]]+['w i','w i'])
    pcont=' '.join(f'(c{x} : Continuous {x})' for x in keys[:j])
    pbox=' '.join(f'(h{x} : ∀ i, Full{c}.covers ({x} i))' for x,c in zip(keys[:j],caps[:j]))
    contargs=' '.join([f'c{x}' for x in keys[:j]]+['continuous_const' for c in caps[j:]]+['cw','cw'])
    bargs=', '.join([f'h{x} i' for x in keys[:j]]+[f'Full{c}.lower_covers (by decide +kernel)' for c in caps[j:]]+['hw i','hw i'])
    apply=' '.join(f'({x} i)' for x in keys[:j])
    L.append(f"""theorem continuous{k} {{X : Type*}} [TopologicalSpace X]
    ({a} : X→ℝ) {pcont} (cw : Continuous w)
    {pbox} (hw : ∀ i, {B}.covers (w i)) :
    Continuous (fun i => ({form} {apply}).eval (w i)) :=
  Full{k}Slope.continuity (f:=fun i => ⟨{args}⟩)
    {contargs} (fun i => ⟨{bargs}⟩)
""")
L.append('end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix')
L.append('#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.FullFRoot')
L.append('#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.RightFRoot')
out=here.parent.parent/'lean/RKCert/ReviewedNative/DIRK11RealRootSelections.lean'
out.write_text('\n'.join(L).rstrip()+'\n')
