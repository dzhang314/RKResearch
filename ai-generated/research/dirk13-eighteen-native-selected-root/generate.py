"""Generate only the native real semantics over the upstream stock trace."""
from pathlib import Path
import argparse
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
stock = ROOT.parent/'dirk13-eighteen-native-rational-root'
sys.path.insert(0, str(stock))
from lattice_program import ops2, consts, out, named, it

p=argparse.ArgumentParser()
p.add_argument('out',type=Path)
args=p.parse_args()
d=args.out.resolve()
d.mkdir(parents=True,exist_ok=True)
native=ROOT.parent/'erk11-seventeen-native-real-root'
N=len(ops2)
W=24
pages=(N+W-1)//W

def rename(t):
    t=t.replace('ERKShort','D13RationalRoot').replace('ERKContraction','D13Contraction')
    return re.sub(r'^(import |public import )(?=(?:Short\w+|BanachRoot|IntervalSound|JetSound|Evaluation|Precondition|MatrixSound|RealRoot)\b)',r'\1D13',t,flags=re.M)

def put(t,n):
    (d/(n+'.lean')).write_text(rename(t))
for n in ['BanachRoot','IntervalSound','JetSound','Evaluation','MatrixSound','RealRoot']:
    t=(native/(n+'.lean')).read_text().replace('1304',str(N))
    t=t.replace('import Mathlib.Tactic.Positivity\n','').replace('by positivity : 0≤(1/2:ℝ)*dist x y','mul_nonneg (by norm_num) dist_nonneg : 0≤(1/2:ℝ)*dist x y')
    put(t,'D13'+n)

# A second interpretation exposes honest individual real scalar formulas.
# The equalities come from the actual reified operations, not their intervals.
put((ROOT/'ValueStep.lean').read_text(),'D13ValueStep')
for j in range(0,N,W):
    n=j//W; importfrom='D13ValueStep' if not n else f'D13Literal{n-1:02}'
    text=[f'import {importfrom}',*(['import D13ValueStep'] if n else []),'namespace D13RationalRoot',
          'set_option maxRecDepth 20000','set_option maxHeartbeats 4000000',
          'set_option linter.unusedTactic false','set_option linter.unnecessarySeqFocus false',
          'set_option linter.unusedVariables false']
    for i,(op,l,r) in enumerate(ops2[j:j+W],j):
        def term(prefix):
            at=lambda idx:f'{prefix} x {idx}' if prefix=='value' else f'lit{idx} x'
            if op==0:
                a,b=consts[l]; return f'(({it(a)}:Int):ℝ) / (({b}:Nat):ℝ)'
            if op==1: return f'x {l}'
            if op==2: return at(l)+' + '+at(r)
            if op==3: return '-('+at(l)+')'
            if op==4: return at(l)+' * '+at(r)
            if op==5: return '('+at(l)+')⁻¹'
            raise AssertionError(op)
        text += [f'noncomputable def lit{i} (x : V8) : ℝ := {term("lit")}',
                 f'theorem reflect{i} (x : V8) : value x {i}=lit{i} x := by']
        if op in (2,4):
            opname,optext=('add','+') if op==2 else ('mul','*')
            text += [f'  have st := step_{opname} x (i:={i}) (l:={l}) (r:={r}) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)',
                     f'  exact st.trans (congrArg₂ (fun a b : ℝ => a {optext} b) (reflect{l} x) (reflect{r} x))']
        elif op in (3,5):
            opname,optext=('neg','-a') if op==3 else ('inv','a⁻¹')
            text += [f'  have st := step_{opname} x (i:={i}) (l:={l}) (by decide +kernel) (by decide +kernel) (by decide)',
                     f'  exact st.trans (congrArg (fun a : ℝ => {optext}) (reflect{l} x))']
        elif op==1:
            text += [f'  exact step_var x (i:={i}) (l:={l}) (by decide +kernel) (by decide +kernel)']
        else:
            a,b=consts[l]
            text += [f'  have st := step_const x (i:={i}) (l:={l}) (by decide +kernel) (by decide +kernel)',
                     f'  have data : shortQ[{l}]! = ({it(a)},{b}) := by decide +kernel',
                     '  rw [data] at st',
                     '  exact st']
    put('\n'.join(text+['end D13RationalRoot','']),f'D13Literal{n:02}')
(d/'literal-map.json').write_text(json.dumps(dict(registers=N,pageWidth=W,outputs=out,named=named),indent=2)+'\n')

from lattice_program import y,g,weight,weightDen,jacobiTerms,jacobiCoeff,a
def ls_expr(w):
    return f'({w.v.numerator}:ℝ) / {w.v.denominator}' if w.v is not None else f'lit{w.i} x'
def deps(i,stop: set[int]):
    if i in stop: return set()
    k,l,r=ops2[i]
    return {i}|(deps(l,stop) if k>=2 else set())|(deps(r,stop) if k in (2,4) else set())
def simp_deps(inds,stop,extra=[]):
    refs=sorted(set.union(set(),*[deps(i,stop) for i in inds]),reverse=True)
    return ','.join([*[f'lit{j}' for j in refs],*extra])

p=[f'import D13Literal{pages-1:02}','import D13RealRoot',
   'import Mathlib.Analysis.Real.Sqrt','import Mathlib.Tactic.FinCases',
   'import Mathlib.LinearAlgebra.Matrix.Notation','import Mathlib.Tactic.LinearCombination',
   'namespace D13RationalRoot','open scoped Matrix',
   'set_option maxRecDepth 30000','set_option maxHeartbeats 5000000',
   'set_option linter.unusedSimpArgs false','set_option linter.unusedTactic false','set_option linter.unnecessarySeqFocus false',
   'noncomputable section',
   'def k (x : V8) : ℝ := x 0','def v (x : V8) : ℝ := x 1',
   'def h (x : V8) : ℝ := x 2','def w (x : V8) : ℝ := x 3',
   'def s (x : V8) : ℝ := x 4',
   'def clock (x : V8) : Fin 6 → ℝ := !['+','.join(map(ls_expr,y))+']',
   'def head (x : V8) : Fin 6 → ℝ := !['+','.join(map(ls_expr,g))+']',
   'def physicalWeight (x : V8) (i : Fin 6) : ℝ :=\n'+
   '  clock x i / (head x i * ∏ j : Fin 6, if j=i then 1 else clock x i-clock x j)',
   'def qa (z : ℝ) : ℝ := (639723378496/104129066587)*z+19331042761861/15619359988050',
   'def qb (z : ℝ) : ℝ := -589862855667/371889523525-(100172076672/14875580941)*z']
p += [f'def {n} (x : V8) : ℝ := lit{i} x' for n,i in named.items()
      if not n.startswith(('lagrangeWeight','jacobi'))]
for i,ww in enumerate(weight):
    den=weightDen[i].i
    dproof=simp_deps([den],{0,1,2,3,4,g[4].i},
                      ['clock','head','Fin.prod_univ_succ','Fin.prod_univ_zero','lit0','lit1','lit2','lit3','lit4'])
    p += [f'theorem weightDen{i} (x : V8) : lit{den} x =',
          f'    head x {i} * ∏ j : Fin 6, if j={i} then 1 else clock x {i}-clock x j := by',
          f'  norm_num [{dproof}] <;> ring_nf <;> simp',
          f'theorem reflectWeight{i} (x : V8) : lit{ww.i} x = physicalWeight x {i} := by',
          f'  rw [physicalWeight,←weightDen{i}]',
          '  norm_num ['+simp_deps([ww.i],{den,0,1,2,3,4,g[4].i},
                        ['clock','lit0','lit1','lit2','lit3','lit4','div_eq_mul_inv'])+']']
for n in (5,6):
    coeff=jacobiCoeff[n-5]
    cstr=lambda q:f'(({q}:ℝ))' if q<0 else f'({q}:ℝ)'
    p += [f'def J{n} (z : ℝ) : ℝ := '+ ' + '.join(cstr(q)+(f'*z^{j}' if j else '') for j,q in enumerate(coeff))]
    for i,tm in enumerate(jacobiTerms[n-5]):
        wt=weight[i].i
        p += [f'theorem jt{n}_{i} (x : V8) : lit{tm.i} x = physicalWeight x {i}*J{n} (s x*clock x {i}) := by',
              f'  rw [←reflectWeight{i}]',
              '  norm_num ['+simp_deps([tm.i],{0,1,2,3,4,wt},
                      [f'J{n}','s','clock','lit0','lit1','lit2','lit3','lit4'])+'] <;> ring_nf <;> simp']
    terms=jacobiTerms[n-5]; outi=out[n-2]
    lhs=' + '.join(f'(physicalWeight x {i}*J{n} (s x*clock x {i}))' for i in range(6))
    p += [f'theorem jacobi{n}_literal (x : V8) : lit{outi} x =',
          f'    ∑ i : Fin 6, physicalWeight x i * J{n} (s x*clock x i) := by',
          f'  have e : lit{outi} x = {lhs} := by',
          '    rw ['+', '.join(f'←jt{n}_{i}' for i in range(6))+'] <;> rfl',
          '  rw [e]',
          '  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]',
          '  change ('+lhs+') = _',
          '  abel']
p += [
'private theorem lift_k (x : V8) (e : lit'+str(out[0])+' x=0) :',
'    22702080000*(k x)^2+44209625600*k x+199463751=0 := by',
'  norm_num ['+simp_deps([out[0]],set(),['k'])+'] at e ⊢',
'  linear_combination e',
'private theorem lift_v (x : V8) (e : lit'+str(out[1])+' x=0) :',
'    (v x)^2+qa (k x)*v x+qb (k x)=0 := by',
'  norm_num ['+simp_deps([out[1]],set(),['k','v','qa','qb'])+'] at e ⊢',
'  linear_combination e',
'private theorem lift_h (x : V8) (e : lit'+str(out[2])+' x=0) :',
'    headLead x*(h x)^2+headLinear x*h x+headConst x=0 := by',
'  simp only ['+simp_deps([out[2]],{2,named["headLead"],named["headLinear"],named["headConst"]})+'] at e',
'  unfold headLead headLinear headConst h',
'  change (lit'+str(named["headLead"])+' x * x 2 + lit'+str(named["headLinear"])+' x) * x 2 + lit'+str(named["headConst"])+' x=0 at e',
'  linear_combination e']
# Frozen rational boxes both select true radicals and guard the analytic sixth amplitude.
bounds={
 'k':(0,-1942859887,-1942859886,10**9),
 'v':(1,121194076,121194080,10**8),
 'h':(2,-254632,-254631,10**6),
 'w':(3,-8319799,-8319797,10**8),
 's':(4,-7028682,-7028681,10**8),
 'headLead':(named['headLead'],764,765,10**4),
 'headLinear':(named['headLinear'],1959,1960,10**5),
}
p += ['''private theorem box_between {q : Box} {x : ℝ} {l u : Int} {d : Nat}
    (hx : q.bound x) (hd : 0 < d)
    (lo : l*U < (d:Int)*q.lo) (hi : (d:Int)*q.hi < u*U) :
    (l:ℝ)/d < x ∧ x < (u:ℝ)/d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have lo' : (l:ℝ)*U < d*(q.lo:ℝ) := by exact_mod_cast lo
  have hi' : (d:ℝ)*(q.hi:ℝ) < u*U := by exact_mod_cast hi
  have v0 := mul_le_mul_of_nonneg_left hx.1 hd'.le
  have v1 := mul_le_mul_of_nonneg_left hx.2 hd'.le
  refine ⟨(div_lt_iff₀ hd').2 ((mul_lt_mul_iff_right₀ Box.u_pos).mp ?_),
          (lt_div_iff₀ hd').2 ((mul_lt_mul_iff_right₀ Box.u_pos).mp ?_)⟩
  · linarith only [lo',v0]
  · linarith only [hi',v1]
''']
for nm,(ii,l,u,den) in bounds.items():
    p += [f'theorem bound_{nm} (x : V8) (hx : x∈Metric.closedBall origin radiusR) :',
          f'    ({l}:ℝ)/{den} < {nm} x ∧ {nm} x < ({u}:ℝ)/{den} := by',
          f'  have a := (true_registers x x (ball_adm hx) (ball_adm hx) {ii} (by decide)).2.2.1',
          f'  rw [reflect{ii}] at a',
          f'  have b := box_between (l:={it(l)}) (u:={it(u)}) (d:={den}) a',
          f'    (by decide) (by decide +kernel) (by decide +kernel)',
          f'  simpa only [{nm},'+(f'lit{ii},' if ii<5 else '')+'Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat] using b']
tail=(ROOT/'SelectedRoot.tail').read_text()
for j,ii in enumerate(out): tail=tail.replace('OUT'+str(j),str(ii))
put('\n'.join(p+[tail]),'D13SelectedRoot')
