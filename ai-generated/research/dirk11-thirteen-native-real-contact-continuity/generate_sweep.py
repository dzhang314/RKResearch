"""Emit exact full-sweep guards and continuity from the shared contact DAG."""
from pathlib import Path

here=Path(__file__).resolve().parent
base=here.parent/'dirk11-thirteen-native-real-contact-signs'/'generate.py'
scope={'__file__':str(base)}
s=base.read_text()
exec(s[:s.index('num0,num1=')],scope)
ops,regs,raw,table,b,z=(scope[k] for k in ['ops','regs','raw','table','b','z'])
numbers=table([scope[k] for k in ('Z','A','P','R')])
domain=('z','a','p','r')
lines=["""module

public import RKCert.ReviewedNative.DIRK11RealContactProjection
public import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section

namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.Sweep
set_option linter.unusedSectionVars false
"""]
for i,v in enumerate(numbers):
    lines.append(f'def b{i} : Box := {b(v)}')
lines.append('structure Domain (x : Inputs) : Prop where')
for i,name in enumerate(domain):
    lines.append(f'  {name} : b{i}.covers x.{name}')
for i,name in enumerate(domain):
    lines.append(f'private theorem c{i} {{x : Inputs}} (h : Domain x) : b{i}.covers (v{i} x) := h.{name}')
support={'c':'const_exact','add':'add_exact','neg':'neg_exact','mul':'mul_sound','inv':'inv_exact'}
for j in sorted(raw)[4:]:
    idx=regs[j]
    op,*vs=ops[j-4]
    if op=='c':
        n,d=vs[0].as_integer_ratio()
        code=f'{support[op]} (b:=b{idx}) (n:={z(n)}) (d:={d}) (by decide +kernel)'
        arg=''
    else:
        arg=' (h : Domain x)'
        code=support[op]+f' (c:=b{idx})'+''.join(
          f' (c{regs[k]} (x:=x)'+(' h' if k<4 or ops[k-4][0]!='c' else '')+')'
          for k in vs)+' (by decide +kernel)'
    lines.append(f'private theorem c{idx} {{x : Inputs}}{arg} : b{idx}.covers (v{idx} x) :=\n  {code}')
# Public range receipts for the subsequent literal mass solve.
for i in (61,63,65,130,133,480,489,490,491,492):
    lines.append(f'theorem covered{i} {{x : Inputs}} (h : Domain x) : b{i}.covers (v{i} x) := c{i} h')
lines.append("""
theorem lead_negative {x : Inputs} (h : Domain x) : v492 x < 0 :=
  negative_of_box (c492 h) (by decide +kernel)

theorem barH_positive {x : Inputs} (h : Domain x) : 0 < (barH x).eval x.r := by
  rw [barH_at_first]
  exact positive_of_box (c478 h) (by decide +kernel)

theorem first_positive {x : Inputs} (h : Domain x) : 0 < x.r :=
  positive_of_box (c3 h) (by decide +kernel)

theorem second_negative {x : Inputs} (h : Domain x) : secondRootClock x < 0 :=
  negative_of_box (c130 h) (by decide +kernel)

theorem gamma_at_r {x : Inputs} (h : Domain x) : (Gamma x).eval x.r=0 :=
  gamma_calibrated x (barH_positive h).ne'

/-- The three real ghost clocks are roots of the same literal
cubic once the remaining second contact has been found. -/
theorem gamma_roots {x : Inputs} (h : Domain x) (mark : value x=0) :
    (Gamma x).eval x.r=0 ∧ (Gamma x).eval (secondRootClock x)=0 ∧
    (Gamma x).eval (thirdRootClock x)=0 := by
  refine ⟨gamma_at_r h,(signal_eq x).symm.trans mark,?_⟩
  exact gamma_trace x (barH_positive h).ne' (lead_negative h).ne
    (ne_of_gt ((second_negative h).trans (first_positive h))) mark

section Continuous
variable {Y : Type*} [TopologicalSpace Y] {f : Y → Inputs}
  (cz : Continuous (fun q => (f q).z)) (ca : Continuous (fun q => (f q).a))
  (cp : Continuous (fun q => (f q).p)) (cr : Continuous (fun q => (f q).r))
  (D : ∀ q, Domain (f q))
include cz ca cp cr D
""")
args='cz ca cp cr D'
for i,name in enumerate(domain):
    lines.append(f'private theorem k{i} : Continuous (fun q => v{i} (f q)) := c{name}')
for j in sorted(raw)[4:]:
    idx=regs[j]
    op,*vs=ops[j-4]
    if op=='c':
        proof='continuous_const'
    else:
        js=[regs[k] for k in vs]
        call=f'(k{js[0]} {args})'
        if op=='neg': proof=call+'.neg'
        elif op=='inv': proof=call+f'.inv₀ (fun q => (inv_sound (c{js[0]} (D q)) (by decide +kernel : reciprocal b{js[0]} b{idx})).2)'
        elif op in ('add','mul'): proof=call+f'.{op} (k{js[1]} {args})'
        else: raise ValueError(op)
    lines.append(f'private theorem k{idx} : Continuous (fun q => v{idx} (f q)) :=\n  {proof}')
lines.append("""
/-- Continuity of the very same signed endpoint contact on
any continuously parametrized subset of the full guarded rectangle. -/
theorem contact_continuous : Continuous (fun q => value (f q)) := k498 cz ca cp cr D

end Continuous
end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.Sweep

#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.Sweep.gamma_roots
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.Sweep.contact_continuous
""")
out=here.parent.parent/'lean/RKCert/ReviewedNative/DIRK11RealContactSweep.lean'
out.write_text('\n'.join(lines).rstrip()+'\n')
print(f'Generated {out} with {len(numbers)-4} interval and continuity steps')
