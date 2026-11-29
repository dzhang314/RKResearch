from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import data as a
from sympy import Poly,Rational,expand,cancel

def cq(x):
    x=Rational(x);q,p=int(x.q),int(x.p)
    return str(p) if q==1 and p>=0 else f'({p})' if q==1 else f'({p} / {q})'
def eqk(x):
    xp=Poly(x,a.k);v=[cq(xp.nth(j))+('' if j==0 else f' * k'+(f'^{j}' if j>1 else '')) for j in range(xp.degree()+1) if xp.nth(j)!=0] if not xp.is_zero else []
    return ' + '.join(v) or '0'
def field_as_k(p):
    return [sum(Rational(str(t))*a.k**j for j,t in enumerate(reversed(x.to_list()))) for x in reversed(p.rep.to_list())]
def poly_lean(cs):return ' + '.join('('+eqk(x)+')'+('' if j==0 else ' * x'+(f'^{j}' if j>1 else ''))for j,x in enumerate(cs) if x!=0)
P,Q,C,R=map(field_as_k,[a.B,a.VQ,a.C,a.R]);g=a.G0;h=a.H0;Y=a.Y0
lam=a.la
lin=lambda arr,t:sum(x*t**j for j,x in enumerate(arr))
inputs=[[y**j for y in Y] for j in range(6)]+[g,h,[y*z for y,z in zip(Y,h)]]
out=[[Y[i],Y[i]**2/2,Y[i]**3/3+g[i],Y[i]**4/4+Rational(3,2)*g[i]+lam*h[i],Y[i]**5/5+Rational(9,5)*g[i]+lin(P,Y[i])*h[i],Y[i]**6/6+2*g[i]+lin(C,Y[i])*h[i],g[i]/2+h[i],lin(Q,Y[i])*h[i],lin(R,Y[i])*h[i]]for i in range(6)]
source=r'''module

public import RKCert.ReviewedNative.DIRK13HermiteProbes
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The six literal low reverse rows of the real width-18 DIRK13
construction. Ordered real ingress of the selected algebraic root and
all nine reads on these actual rows are checked independently. -/
namespace RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix

open scoped Matrix
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

abbrev Vec6 := Fin 6 → ℝ

def eqn (k : ℝ) : ℝ := 22702080000*k^2+44209625600*k+199463751

noncomputable def y : Vec6 := ![YDATA]
noncomputable def g : Vec6 := ![GDATA]
noncomputable def h (k : ℝ) : Vec6 := ![HDATA]

noncomputable def taps (k : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := !![MDATA]

noncomputable def P (x : ℝ) : ℝ := PDATA
noncomputable def Q (x : ℝ) : ℝ := QDATA
noncomputable def C (k x : ℝ) : ℝ := CDATA
noncomputable def R (k x : ℝ) : ℝ := RDATA

theorem taps_lower (k : ℝ) : (taps k).IsLowerTriangular := by
  intro i j hij
  change i<j at hij
  fin_cases i <;> fin_cases j <;> norm_num [taps] at *

'''
for key,val in [('YDATA',','.join(map(eqk,Y))),('GDATA',','.join(map(eqk,g))),('HDATA',','.join(map(eqk,h))),('MDATA',';\n  '.join(','.join(map(eqk,row)) for row in a.rows)),('PDATA',poly_lean(P)),('QDATA',poly_lean(Q)),('CDATA',poly_lean(C)),('RDATA',poly_lean(R))]:source=source.replace(key,val)
ls=['(1 : Vec6)','y','y^2','y^3','y^4','y^5','g','h k','y*h k']
rs=['y','fun i => y i^2/2','fun i => y i^3/3+g i','fun i => y i^4/4+3*g i/2+'+cq(lam)+'*h k i','fun i => y i^5/5+9*g i/5+h k i*P (y i)','fun i => y i^6/6+2*g i+h k i*C k (y i)','fun i => g i/2+h k i','fun i => h k i*Q (y i)','fun i => h k i*R k (y i)']
names=['one','clock','clock2','clock3','clock4','clock5','head','spread','clockSpread']
for j,(l,r) in enumerate(zip(ls,rs)):
    rr='('+r+')'
    source+=f'theorem read_{names[j]} (k : ℝ) '+('(hk : eqn k=0) ' if j in [5,7,8] else '')+f':\n    mat (taps k) ({l}) = {rr} := by\n'+('  unfold eqn at hk\n' if j in [5,7,8] else '')+'  ext i\n  fin_cases i\n'
    uses=False
    for i in range(6):
        v=cancel(a.act(a.rows[i],inputs[j])-out[i][j]);nu,d=v.as_numer_denom();p,q=Poly(nu,a.k).div(a.F);assert q.is_zero
        rat=Rational(p.as_expr()/d); uses |= rat!=0
        source+='  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,\n      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul]'
        source+=' <;> ring\n' if rat==0 else f' <;> linear_combination {cq(rat)} * hk\n'
    assert uses==(j in [5,7,8]),(j,uses)
    source+='\n'
source+=r'''noncomputable def discriminant : ℝ := 44209625600^2-4*22702080000*199463751
noncomputable def zHead : ℝ := (-44209625600-Real.sqrt discriminant)/(2*22702080000)

theorem threshold : 0 < discriminant := by norm_num [discriminant]

theorem zHead_eqn : eqn zHead=0 := by
  have sq := Real.sq_sqrt (le_of_lt threshold)
  unfold eqn zHead
  unfold discriminant at sq ⊢
  linear_combination (1/90808320000:ℝ) * sq

theorem zHead_box : (-1.9428601:ℝ)<zHead ∧ zHead<(-1.9428597:ℝ) := by
  have lo : (44004295558:ℝ) < Real.sqrt discriminant :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num [discriminant])
  have hi : Real.sqrt discriminant < (44004295559:ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num [discriminant])
  unfold zHead
  constructor <;> linarith

theorem zHead_tight : (-1.942859887:ℝ)<zHead ∧ zHead<(-1.942859886:ℝ) := by
  have lo : (44004295558:ℝ) < Real.sqrt discriminant :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num [discriminant])
  have hi : Real.sqrt discriminant < (44004295559:ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num [discriminant])
  unfold zHead
  constructor <;> linarith

noncomputable def qa (k : ℝ) : ℝ :=
  (639723378496/104129066587)*k + 19331042761861/15619359988050
noncomputable def qb (k : ℝ) : ℝ :=
  -589862855667/371889523525 - (100172076672/14875580941)*k
noncomputable def vDisc (k : ℝ) : ℝ := qa k^2-4*qb k
noncomputable def vHead : ℝ := (-qa zHead-Real.sqrt (vDisc zHead))/2

theorem qa_bounds : (-10.698446735:ℝ)<qa zHead ∧ qa zHead<(-10.698446728:ℝ) := by
  obtain ⟨lo,hi⟩ := zHead_tight
  unfold qa
  constructor <;> linarith

theorem qb_bounds : (11.497083435:ℝ)<qb zHead ∧ qb zHead<(11.497083443:ℝ) := by
  obtain ⟨lo,hi⟩ := zHead_tight
  unfold qb
  constructor <;> linarith

theorem vDisc_bounds : (8.27456515:ℝ)^2 < vDisc zHead ∧ vDisc zHead < (8.27456520:ℝ)^2 := by
  obtain ⟨lo,hi⟩ := qa_bounds
  obtain ⟨loB,hiB⟩ := qb_bounds
  have a : 0 < -qa zHead := by linarith
  have ha : (-qa zHead-(10.698446728:ℝ))*(-qa zHead+10.698446728)>0 :=
    mul_pos (by linarith) (by linarith)
  have hb : ((10.698446735:ℝ)+qa zHead)*(10.698446735-qa zHead)>0 :=
    mul_pos (by linarith) (by linarith)
  unfold vDisc
  constructor <;> nlinarith

theorem vDisc_pos : 0 < vDisc zHead := lt_trans (by norm_num) vDisc_bounds.1

theorem vHead_eqn : vHead^2+qa zHead*vHead+qb zHead=0 := by
  have h := Real.sq_sqrt (le_of_lt vDisc_pos)
  unfold vHead
  unfold vDisc at h ⊢
  linear_combination (1/4:ℝ)*h

theorem vHead_box : (1.21194076:ℝ)<vHead ∧ vHead<(1.21194080:ℝ) := by
  obtain ⟨al,au⟩ := qa_bounds
  have low : (8.27456515:ℝ)<Real.sqrt (vDisc zHead) :=
    (Real.lt_sqrt (by norm_num)).2 vDisc_bounds.1
  have high : Real.sqrt (vDisc zHead)<(8.27456520:ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 vDisc_bounds.2
  unfold vHead
  constructor <;> linarith

end RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix

#print axioms RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix.read_spread
#print axioms RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix.read_clockSpread
#print axioms RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix.zHead_eqn
#print axioms RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix.vHead_eqn
#print axioms RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix.vHead_box
'''
sys.stdout.write(source)
