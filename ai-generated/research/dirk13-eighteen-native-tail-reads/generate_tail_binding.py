"""Bind the exact quadratic certificates to the selected root registers."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "dirk13-eighteen-native-rational-root"))
import lattice_program as l

def reachable(i, stop):
    if i in stop: return []
    op,a,b=l.ops2[i]
    return [i]+(reachable(a,stop) if op>=2 else [])+(reachable(b,stop) if op in (2,4) else [])
def us(i, extra, stop=()):
    ids=sorted(set(reachable(i,set(stop)|{0,1,2,3,4})),reverse=True)
    return '['+','.join([*extra,*(f'lit{i}' for i in ids),
                         'k','v','h','w','s','lit0','lit1','lit2','lit3','lit4'])+']'

code = '''import D13FifthAlgebra
import Mathlib.Tactic.Linarith

namespace RKResearch.Certified.Graded.DIRK13Tail
open D13RationalRoot
open RKResearch.Certified.Graded.DIRK13Density
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def p1At (K eta Y : ℝ) := pAt K Y+eta*mAt K Y
def p2At (K eta V Y : ℝ) := Y*pAt K Y+eta*V*mAt K Y
def jp1At (K eta Y : ℝ) := pJ K Y+eta*mJ K Y
def jp2At (K eta V Y : ℝ) := xpJ K Y+eta*V*mJ K Y
def tp1At (K eta Y : ℝ) := pT K Y+eta*mT K Y
def tp2At (K eta V Y : ℝ) := xpT K Y+eta*V*mT K Y
def m6At (K V Y : ℝ) := (Y-V)*mAt K Y
def gapD (K eta V Y : ℝ) := jp2At K eta V Y-Y*jp1At K eta Y
def gapE (K eta V Y : ℝ) :=
  tp2At K eta V Y-Y*tp1At K eta Y+(Y-1)*kappa+Y*QAt K Y-RAt K Y
def gapB (K eta Y : ℝ) := tp1At K eta Y-kappa-QAt K Y

private theorem minus_root {A B C U : ℝ} (A0 : A≠0) (dd : 0≤B^2-4*A*C)
    (root : U=(-B-Real.sqrt (B^2-4*A*C))/(2*A)) : A*U^2+B*U+C=0 := by
  have q : 2*A*U+B= -Real.sqrt (B^2-4*A*C) := by
    rw [root]
    field_simp [A0] <;> ring
  have z : (2*A*U+B)^2=B^2-4*A*C := by rw [q,neg_sq,Real.sq_sqrt dd]
  have r : (4*A)*(A*U^2+B*U+C)=0 := by linear_combination z
  exact (mul_eq_zero.mp r).resolve_left (mul_ne_zero (by norm_num) A0)

theorem selected_k_zero (x : V8) (S : SelectedRoot x) : kRoot (k x)=0 := by
  exact minus_root (A:=22702080000) (B:=44209625600) (C:=199463751)
    (by norm_num) (by norm_num) S.selectedK

theorem selected_v_zero (x : V8) (S : SelectedRoot x) : vRoot (k x) (v x)=0 := by
  have aa : qa (k x)< -10 := by unfold qa; linarith only [(bound_k x S.inBox).2]
  have bb : qb (k x)<12 := by unfold qb; linarith only [(bound_k x S.inBox).1]
  have dd : 0≤qa (k x)^2-4*(1:ℝ)*qb (k x) := by
    nlinarith only [aa,bb,sq_nonneg (qa (k x)+10)]
  apply (show (1:ℝ)*(v x)^2+qa (k x)*v x+qb (k x)=0 → vRoot (k x) (v x)=0 from
    fun e=>by simpa only [vRoot,one_mul] using e)
  apply minus_root one_ne_zero dd
  simpa only [mul_one] using S.selectedV

theorem selected_h_zero (x : V8) (S : SelectedRoot x) :
    headLead x*(h x)^2+headLinear x*h x+headConst x=0 :=
  minus_root S.leadPos.ne' S.sixthDisc.le S.selectedH
'''.splitlines()
# Linearized evaluations in the already selected k, v, w and interpolation slope.
defs = dict(
 AA=['AA'],II=['II'],mAt=['mAt'],pAt=['pAt'],
 p1At=['p1At','pAt','mAt','fifthSlope'],
 jp1At=['jp1At','pJ','mJ','fifthSlope'],
 m6At=['m6At','mAt'],
 gapD=['gapD','jp2At','jp1At','pJ','mJ','xpJ','fifthSlope'],
 gapE=['gapE','tp1At','tp2At','pT','mT','xpT','kappa','QAt','RAt','fifthSlope'],
 gapB=['gapB','tp1At','pT','mT','kappa','QAt','fifthSlope'],
)
ids = [
 (l.av,'AA','(k x) (v x)'), (l.iv,'II','(k x) (v x)'),
 (l.mv,'mAt','(k x) (v x)'), (l.ev(l.p,l.v),'pAt','(k x) (v x)'),
 (l.pp,'p1At','(k x) (fifthSlope x) (w x)'),
 (l.jp,'jp1At','(k x) (fifthSlope x) (w x)'),
 (l.mm,'m6At','(k x) (v x) (w x)'),
 (l.dp,'gapD','(k x) (fifthSlope x) (v x) (w x)'),
 (l.co,'gapE','(k x) (fifthSlope x) (v x) (w x)'),
 (l.ll,'gapB','(k x) (fifthSlope x) (w x)'),
]
for reg, nm, args in ids:
    c=reg.i
    code += [
        '',f'theorem lit_{nm}{c} (x : V8) : lit{c} x={nm} {args} := by',
        '  norm_num '+us(c,defs[nm],{l.eta.i})+' <;> ring',
    ]
code += f'''
theorem literal_fifth_amp (x : V8) : fifthAmp x= -II (k x) (v x) / AA (k x) (v x) := by
  unfold fifthAmp lit{l.hv.i} lit{l.ops2[l.hv.i][1]} lit{l.ops2[l.hv.i][2]}
  rw [lit_II{l.iv.i},lit_AA{l.av.i},div_eq_mul_inv]

theorem literal_fifth_slope (x : V8) :
    fifthSlope x=(fifthAmp x-pAt (k x) (v x))/mAt (k x) (v x) := by
  unfold fifthSlope
  unfold lit{l.eta.i} lit{l.ops2[l.eta.i][1]} lit{l.ops2[l.eta.i][2]}
  unfold lit{l.ops2[l.ops2[l.eta.i][1]][2]}
  rw [lit_pAt{ids[3][0].i},lit_mAt{l.mv.i}]
  simp [fifthAmp,sub_eq_add_neg,div_eq_mul_inv]

theorem literal_fifth_guard (x : V8) (hx : InRootBox x) : AA (k x) (v x)≠0 := by
  have e := baseRange x hx {l.av.i} (by decide)
  rw [reflect{l.av.i}] at e
  exact (boxStrictPos (by decide +kernel) e).ne'.trans_eq_on_right (by rfl) |>.resolve_right (by rfl)
'''.splitlines()
# Replace the terminal guard line by direct substitution of the binding.
code[-1] = f'  rw [lit_AA{l.av.i}] at e\n  exact (boxStrictPos (by decide +kernel) e).ne\''
code += f'''
theorem literal_fifth_hull (x : V8) (hx : InRootBox x) : mAt (k x) (v x)≠0 := by
  have e := baseRange x hx {l.mv.i} (by decide)
  rw [reflect{l.mv.i},lit_mAt{l.mv.i}] at e
  exact (boxStrictPos (by decide +kernel) e).ne'

theorem literal_sixth_hull (x : V8) (hx : InRootBox x) : m6At (k x) (v x) (w x)≠0 := by
  have e := baseRange x hx {l.mm.i} (by decide)
  rw [reflect{l.mm.i},lit_m6At{l.mm.i}] at e
  exact (boxStrictNeg (by decide +kernel) e).ne

theorem selected_fifth_paid (x : V8) (S : SelectedRoot x) :
    pJ (k x) (v x)+fifthSlope x*mJ (k x) (v x)+
      fifthAmp x*(LAt (k x) (v x)+fifthSlope x*mT (k x) (v x))=0 ∧
    II (k x) (v x)+fifthAmp x*AA (k x) (v x)=0 :=
  fifth_paid _ _ _ _ (selected_k_zero x S) (selected_v_zero x S)
    (literal_fifth_guard x S.inBox) (literal_fifth_hull x S.inBox)
    (literal_fifth_amp x) (literal_fifth_slope x)

theorem selected_sixth_shift (x : V8) (S : SelectedRoot x) :
    0<h x-p1At (k x) (fifthSlope x) (w x) := by
  simpa only [secondShift,lit_p1At{l.pp.i}] using actual_shift_denom x S.inBox

/-- The sixth-proper normalized quadratic pays the remaining YH read
after the eight ordinary and H taps, with no numerical premise. -/
theorem selected_sixth_paid (x : V8) (S : SelectedRoot x) :
    (h x-p1At (k x) (fifthSlope x) (w x))*
      (gapD (k x) (fifthSlope x) (v x) (w x)+h x*gapE (k x) (fifthSlope x) (v x) (w x)) -
      fifthSlope x*m6At (k x) (v x) (w x)*
        (jp1At (k x) (fifthSlope x) (w x)+h x*gapB (k x) (fifthSlope x) (w x))=0 := by
  have e := selected_h_zero x S
  simp only [headLead,headLinear,headConst,
    {','.join(f'lit{i}' for i in sorted(set(reachable(l.bb.i,{l.co.i,l.dp.i,l.pp.i,l.jp.i,l.ll.i,l.mm.i,l.eta.i})+reachable(l.cc.i,{l.co.i,l.dp.i,l.pp.i,l.jp.i,l.ll.i,l.mm.i,l.eta.i})),reverse=True))},
    lit_gapE{l.co.i},lit_gapD{l.dp.i},lit_p1At{l.pp.i},lit_jp1At{l.jp.i},lit_gapB{l.ll.i},lit_m6At{l.mm.i}] at e
  simp only [fifthSlope] at e ⊢
  linear_combination e

#print axioms selected_fifth_paid
#print axioms selected_sixth_paid
#print axioms literal_sixth_hull

end
end RKResearch.Certified.Graded.DIRK13Tail
'''.splitlines()
Path(sys.argv[1]).write_text('\n'.join(code)+'\n')
