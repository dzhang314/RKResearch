"""Produce real range proofs for the 306 extra density registers."""
from pathlib import Path
import sys
import re
from geometry_tape import *
from lattice_program import it

dest=Path(sys.argv[1]).resolve()
dest.mkdir(parents=True,exist_ok=True)
width=24
def put(name,content):
    src='\n'.join(content)+'\n'
    src=re.sub(r'(?<=[A-Za-z0-9).])<(?=[A-Za-z0-9(])',' < ',src)
    (dest/(name+'.lean')).write_text(src)
deps=set()
for op,l,r in ops2[old_count:]:
    if op>=2 and l<old_count: deps.add(l)
    if op in (2,4) and r<old_count: deps.add(r)
deps.update(q.i for q in xs if q.i<old_count)
p=['import D13SelectedRoot','namespace D13RationalRoot',
   'set_option maxHeartbeats 2000000',
   'noncomputable section',
   '''abbrev InRootBox (x : V8) := x∈Metric.closedBall origin radiusR

theorem baseRange (x : V8) (hx : InRootBox x) (i : Nat) (hi : i<583) :
    (logged i).jb.x.bound (value x i) :=
  (true_registers x x (ball_adm hx) (ball_adm hx) i hi).2.2.1

theorem boxStrictPos {q : Box} {v : ℝ} (hp : 0<q.lo) (h : q.bound v) : 0<v := by
  have p : (0:ℝ)<q.lo := by exact_mod_cast hp
  have z : 0 < v*(U:ℝ) := p.trans_le h.1
  exact (mul_lt_mul_iff_left₀ Box.u_pos).mp (by simpa only [zero_mul] using z)

theorem boxStrictNeg {q : Box} {v : ℝ} (hp : q.hi<0) (h : q.bound v) : v<0 := by
  have p : (q.hi:ℝ)<0 := by exact_mod_cast hp
  have z : v*(U:ℝ)<0 := h.2.trans_lt p
  exact (mul_lt_mul_iff_left₀ Box.u_pos).mp (by simpa only [zero_mul] using z)

theorem boxStrictOrder {q r : Box} {u v : ℝ} (sep : q.hi<r.lo)
    (hq : q.bound u) (hr : r.bound v) : u<v := by
  have se : (q.hi:ℝ)<r.lo := by exact_mod_cast sep
  exact (mul_lt_mul_iff_left₀ Box.u_pos).mp (hq.2.trans_lt (se.trans_le hr.1))
''']
for i in sorted(deps):
    p += [f'abbrev gbox{i} : Box := (logged {i}).jb.x',
          f'def gv{i} (x : V8) : ℝ := lit{i} x',
          f'theorem gr{i} (x : V8) (hx : InRootBox x) : gbox{i}.bound (gv{i} x) := by',
          f'  have e := baseRange x hx {i} (by decide)',
          f'  rw [reflect{i}] at e',
          '  exact e']
put('D13DensityPrimitiveRange',p+['end','end D13RationalRoot'])
prev='D13DensityPrimitiveRange'
for j in range(old_count,len(ops2),width):
    name=f'D13DensityRange{(j-old_count)//width:02}'
    p=[f'import {prev}','namespace D13RationalRoot','noncomputable section',
       'set_option maxHeartbeats 2000000','set_option linter.unusedVariables false']
    for i,(opcode,l,r) in enumerate(ops2[j:j+width],j):
        lo,hi=tape[i][1].l,tape[i][1].h
        p += [f'def gbox{i} : Box := ⟨{it(lo)},{it(hi)}⟩']
        if opcode==0:
            aa,bb=consts[l]; op=f'(({it(aa)}:Int):ℝ)/(({bb}:Nat):ℝ)'
            tbl=f'Box.literal {it(aa)} {bb}=gbox{i}'
            rhs=f'Box.bound_rat {it(aa)} {bb} (by decide)'
        elif opcode in (2,4):
            nm,sym=('add','+') if opcode==2 else ('mul','*')
            op=f'gv{l} x {sym} gv{r} x';tbl=f'gbox{l}.{nm} gbox{r}=gbox{i}'
            rhs=f'Box.bound_{nm} (gr{l} x hx) (gr{r} x hx)'
        elif opcode==3:
            op=f'-(gv{l} x)';tbl=f'gbox{l}.neg=gbox{i}'
            rhs=f'Box.bound_neg (gr{l} x hx)'
        elif opcode==5:
            op=f'(gv{l} x)⁻¹';tbl=f'gbox{l}.inv?=some gbox{i}'
            rhs=None
        else:
            raise ValueError(opcode)
        p += [f'def gv{i} (x : V8) : ℝ := {op}',
              f'theorem gstep{i} : {tbl} := by decide +kernel',
              f'theorem gr{i} (x : V8) (hx : InRootBox x) : gbox{i}.bound (gv{i} x) := by']
        if rhs is None:
            p += [f'  exact (Box.bound_inv (gr{l} x hx) gstep{i}).2']
        else:
            p += [f'  have hh := {rhs}',f'  rw [gstep{i}] at hh','  exact hh']
    put(name,p+['end','end D13RationalRoot'])
    prev=name
last=[f'import {prev}','namespace D13RationalRoot','noncomputable section']
fields={'gamma':co[-1],'approxDefect':defect}
fields.update({f'fence{i}':q for i,q in enumerate(fences)})
for n,w in fields.items():
    pos=ss(w)>0
    stmt=f'0<gv{w.i} x' if pos else f'gv{w.i} x<0'
    lemma='boxStrictPos' if pos else 'boxStrictNeg'
    last += [f'theorem {n}_sign (x : V8) (hx : InRootBox x) : {stmt} :=',
             f'  {lemma} (by decide +kernel) (gr{w.i} x hx)']
for i,x in enumerate(xs):
    p=ss(x)>0
    lemma='boxStrictPos' if p else 'boxStrictNeg'
    direction="ne'" if p else 'ne'
    last += [f'theorem presite_{i}_nonzero (x : V8) (hx : InRootBox x) : gv{x.i} x≠0 :=',
             f'  ({lemma} (by decide +kernel) (gr{x.i} x hx)).{direction}']
for i,x in enumerate(xs):
    for j,w in enumerate(xs[:i]):
        f,g=(x,w) if tape[x.i][1].hi<tape[w.i][1].lo else (w,x)
        last += [f'theorem presite_{i}_{j}_sep (x : V8) (hx : InRootBox x) : gv{f.i} x<gv{g.i} x :=',
                 f'  boxStrictOrder (by decide +kernel) (gr{f.i} x hx) (gr{g.i} x hx)']
last += ['#print axioms gamma_sign','#print axioms approxDefect_sign','end','end D13RationalRoot']
put('D13DensityRawGuards',last)

# Actual polynomial and signed-weight interpretation, separate from the range tables.
def closure(i, stop):
    if i in stop: return set()
    op,l,r=ops2[i]
    return {i}|(closure(l,stop) if op>=2 else set())|(closure(r,stop) if op in (2,4) else set())
def simplify(i,stop,extra=()):
    cl=sorted(closure(i,set(stop)),reverse=True)
    names=[]
    for j in cl:
        if j>=old_count or j in deps: names.append(f'gv{j}')
        if j<old_count: names.append(f'lit{j}')
    names+=list(extra)
    return '['+','.join(dict.fromkeys(names))+']'
def leanr(q):
    q=Fraction(str(q))
    return f'({q.numerator}:ℝ)/{q.denominator}'
def rexpr(i):
    return f'gv{i} x' if i>=old_count or i in deps else f'lit{i} x'
def wref(q):return rexpr(q.i)
def finite_sum(ts):
    return ' + '.join('('+t+')' for t in ts)
def rewrs(lst): return 'rw ['+','.join(lst)+']'
def same_or_simp(i,stop,extra=()):
    simp=simplify(i,stop,extra)
    return '  rfl' if simp=='[]' else f'  norm_num {simp} <;> ring_nf <;> simp'
p=['import D13DensityActual','import D13DensityRawGuards',
   'import Mathlib.Tactic.FinCases','import Mathlib.Tactic.LinearCombination',
   'namespace RKResearch.Certified.Graded.DIRK13Density',
   'open D13RationalRoot Polynomial','open scoped Polynomial Matrix',
   'noncomputable section','set_option maxHeartbeats 4000000',
   'set_option linter.unusedSimpArgs false','set_option linter.unusedTactic false',
   'set_option linter.unnecessarySeqFocus false','set_option linter.unreachableTactic false']
for i,xq in enumerate(xs):
    p += [f'theorem site_lit{i} (x : V8) : {wref(xq)}=Xsite x {i} := by',
          same_or_simp(xq.i,{0,1,2,3,4},['Xsite','clock','s','gv4','lit0','lit1','lit2','lit3','lit4'])]
for i,wi in enumerate(weight):
    p += [f'theorem weight_lit{i} (x : V8) : {wref(wi)}=physicalWeight x {i} :=',
          f'  reflectWeight{i} x']
ssids=[w.i for w in xs]; wtids=[w.i for w in weight]
# Group moment contributions by indices; do not expand any actual weight.
for j,terms in enumerate(mterms):
    for i,q in enumerate(terms):
        p += [f'private theorem betaT{j}_{i} (x : V8) : {wref(q)}=physicalWeight x {i}*(Xsite x {i})^{j} := by',
              '  '+rewrs([f'←weight_lit{i}',f'←site_lit{i}']),
              same_or_simp(q.i,ssids+wtids,['pow_zero','pow_one','mul_one'])]
    lhs=finite_sum([f'physicalWeight x {i}*(Xsite x {i})^{j}' for i in range(6)])
    p += [f'theorem betaM{j} (x : V8) : {wref(mom[j])}=∑ i : Fin 6, physicalWeight x i*(Xsite x i)^{j} := by',
          '  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]',
          '  change _ = '+ '(' + ' + ('.join(f'physicalWeight x {i}*(Xsite x {i})^{j}' for i in range(6))+')'*6,
          '  '+rewrs([f'←betaT{j}_{i}' for i in range(6)]),
          same_or_simp(mom[j].i,[q.i for q in terms])]
# Hide the already verified moments before expanding the outer product.
p += ['def measuredMom (x : V8) : Fin 5 → ℝ := !['+','.join(wref(q) for q in mom)+']',
      'private theorem betaVector (x : V8) :',
      '    (fun k : Fin 5=>∑ i : Fin 6, physicalWeight x i*(Xsite x i)^(k:ℕ))=measuredMom x := by',
      '  funext i','  fin_cases i']
p += [f'  · exact (betaM{i} x).symm' for i in range(5)]
for j,q in enumerate(co):
    p += [f'theorem coef_lit{j} (x : V8) : {wref(q)}=coeff (Xsite x) (physicalWeight x) {j} := by',
          '  unfold coeff',
          '  rw [betaVector,Matrix.mulVec_apply_eq_sum]',
          same_or_simp(q.i,[c.i for c in mom],['betaInv','measuredMom','Fin.sum_univ_succ'])]
p += ['def measuredCoef (x : V8) : Fin 5 → ℝ := !['+','.join(wref(q) for q in co)+']',
      'private theorem coefVector (x : V8) : coeff (Xsite x) (physicalWeight x)=measuredCoef x := by',
      '  funext i','  fin_cases i']
p += [f'  · exact (coef_lit{i} x).symm' for i in range(5)]
for j,q in enumerate(fences):
    lo,hi=brackets[j//2]
    pt=(lo,hi)[j%2]
    p += [f'theorem fence_expr{j} (x : V8) : {wref(q)}=(density (Xsite x) (physicalWeight x)).eval ({leanr(pt)}) := by',
          '  rw [density,coefVector]',
          same_or_simp(q.i,[c.i for c in co],['pOf','measuredCoef','eval_finsetSum','eval_mul','eval_pow',
              'Fin.sum_univ_succ'])]
# Strict signed results with original mathematical scalar formulas.
for j,q in enumerate(fences):
    lo,hi=brackets[j//2]
    pt=(lo,hi)[j%2]
    val=f'(density (Xsite x) (physicalWeight x)).eval ({leanr(pt)})'
    st=f'0<{val}' if ss(q)>0 else f'{val}<0'
    p += [f'theorem fence_bound{j} (x : V8) (hx : InRootBox x) : {st} := by',
          f'  rw [←fence_expr{j}]',f'  exact fence{j}_sign x hx']
p += ['theorem actual_density_lead_pos (x : V8) (hx : InRootBox x) :',
      '    0<(density (Xsite x) (physicalWeight x)).coeff 4 := by',
      '  rw [density_coeff4,←coef_lit4]','  exact gamma_sign x hx']
for i,q in enumerate(v7):
    p += [f'private theorem jac7_term{i} (x : V8) : {wref(q)}=physicalWeight x {i}*jac7.eval (Xsite x {i}) := by',
          '  '+rewrs([f'←weight_lit{i}',f'←site_lit{i}']),
          same_or_simp(q.i,ssids+wtids,['jac7','pOf','j7c','eval_finsetSum','eval_mul','eval_pow','Fin.sum_univ_succ'])]
p += [f'theorem jac7_sum (x : V8) : {wref(v7sum)}=quad (physicalWeight x) (Xsite x) jac7 := by',
      '  simp only [quad_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]',
      '  change _ = '+ '(' + ' + ('.join(f'physicalWeight x {i}*jac7.eval (Xsite x {i})' for i in range(6))+')'*6,
      '  '+rewrs([f'←jac7_term{i}' for i in range(6)]),
      same_or_simp(v7sum.i,[q.i for q in v7])]
p += [f'theorem measured_bush_expr (x : V8) : {wref(defect)}=',
      '    14*quad (physicalWeight x) (Xsite x) jac7/(11440*(density (Xsite x) (physicalWeight x)).coeff 4) := by',
      '  rw [density_coeff4,←coef_lit4,←jac7_sum]',
      '  rw [mul_comm (11440:ℝ),div_eq_mul_inv]',
      same_or_simp(defect.i,[v7sum.i,co[-1].i])]
p += ['theorem actual_next_bush_neg (x : V8) (hx : InRootBox x) :',
      '    14*quad (physicalWeight x) (Xsite x) jac7/(11440*(density (Xsite x) (physicalWeight x)).coeff 4)<0 := by',
      '  rw [←measured_bush_expr]','  exact approxDefect_sign x hx']
p += ["""private theorem relSmall {q : Box} {u : ℝ} (h : q.bound u)
    (le : (100:Int)*q.hi < 19*U) : u < (19:ℝ)/100 := by
  have h1 : (100:ℝ)*q.hi < 19*(U:ℝ) := by exact_mod_cast le
  have h2 := mul_le_mul_of_nonneg_left h.2 (show (0:ℝ)≤100 by norm_num)
  apply (lt_div_iff₀ (show (0:ℝ)<100 by norm_num)).2
  apply (mul_lt_mul_iff_left₀ Box.u_pos).mp
  linarith only [h1,h2]""",
      'theorem prescribedSmall (x : V8) (h : InRootBox x) (i : Fin 6) : Xsite x i < (19:ℝ)/100 := by',
      '  fin_cases i']
for i,xi in enumerate(xs):
    p += [f'  · change Xsite x {i} < (19:ℝ)/100',f'    rw [←site_lit{i}]',f'    exact relSmall (gr{xi.i} x h) (by decide +kernel)']
p += ['theorem prescribedNonzero (x : V8) (h : InRootBox x) (i : Fin 6) : Xsite x i ≠ 0 := by',
      '  fin_cases i']
for i,xi in enumerate(xs):
    p += [f'  · change Xsite x {i} ≠ 0',f'    rw [←site_lit{i}]',f'    exact presite_{i}_nonzero x h']
p += ['theorem prescribedDistinct (x : V8) (h : InRootBox x) : Function.Injective (Xsite x) := by',
      '  intro i j e','  fin_cases i <;> fin_cases j']
for i,xi in enumerate(xs):
    for j,xj in enumerate(xs):
        if i==j:
            p += ['  · rfl']
            continue
        i0,j0=(i,j) if tape[xi.i][1].hi<tape[xj.i][1].lo else (j,i)
        p += [f'  · have z := presite_{max(i,j)}_{min(i,j)}_sep x h',
              f'    rw [site_lit{i0},site_lit{j0}] at z',
              f'    exact ((ne_of_lt z) {"e" if i==i0 else "e.symm"}).elim']
p += ['#print axioms actual_density_lead_pos','#print axioms actual_next_bush_neg']
p += ['end','end RKResearch.Certified.Graded.DIRK13Density']
put('D13DensityFence',p)
