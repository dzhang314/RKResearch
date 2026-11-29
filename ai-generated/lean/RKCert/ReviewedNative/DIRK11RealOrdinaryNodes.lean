module

public import RKCert.ReviewedNative.DIRK11RealOrdinaryBounds
public import RKCert.ReviewedNative.DIRK11RealSecondSquare

@[expose] public section

/-! The three actual ordinary roots are distinct from X=1, a, and
the reverse origin. This binds the four-site identity to the same
real contact branch and to the pure seven-stage quadrature. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample

open RealInterval.IntegerTrace Polynomial Set
open scoped Polynomial Matrix

theorem z_actual_bounds (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    4/9<x.z ∧ x.z<5/11 := by
  have z := (Contact.Sweep.b0.covers_iff _).mp d.z
  have l : (4/9:ℝ)<Contact.Sweep.b0.lowerPoint := by norm_num [Contact.Sweep.b0,Box.lowerPoint,scale]
  have u : Contact.Sweep.b0.upperPoint<(5/11:ℝ) := by norm_num [Contact.Sweep.b0,Box.upperPoint,scale]
  exact ⟨l.trans_le z.1,z.2.trans_lt u⟩

theorem a_actual_bounds (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    47/100<x.a ∧ x.a<48/100 := by
  have h := (Contact.Sweep.b1.covers_iff _).mp d.a
  have l : (47/100:ℝ)<Contact.Sweep.b1.lowerPoint := by norm_num [Contact.Sweep.b1,Box.lowerPoint,scale]
  have u : Contact.Sweep.b1.upperPoint<(48/100:ℝ) := by norm_num [Contact.Sweep.b1,Box.upperPoint,scale]
  exact ⟨l.trans_le h.1,h.2.trans_lt u⟩

private theorem exists_sign_root (f : ℝ→ℝ) (co : Continuous f) (b : Box) (hl : b.lo≤b.hi)
    (opp : f b.lowerPoint*f b.upperPoint<0) : ∃ u, b.covers u ∧ f u=0 := by
  have co := co.continuousOn (s:=Icc b.lowerPoint b.upperPoint)
  have h := ((b.covers_iff _).1 (b.lower_covers hl)).2
  obtain ⟨u,hu,eq⟩ : ∃ u∈Icc b.lowerPoint b.upperPoint, f u=0 := by
    rcases mul_neg_iff.mp opp with ⟨lp,un⟩ | ⟨ln,up⟩
    · exact intermediate_value_Icc' h co ⟨un.le,lp.le⟩
    · exact intermediate_value_Icc h co ⟨ln.le,up.le⟩
  exact ⟨u,(b.covers_iff _).2 hu,eq⟩

private theorem j_interval {j : ℝ} (h : OrdinaryBounds.JBox.covers j) : 1/10<j ∧ j<1/5 := by
  have e := (OrdinaryBounds.JBox.covers_iff _).1 h
  have l : (1/10:ℝ)<OrdinaryBounds.JBox.lowerPoint := by
    norm_num [OrdinaryBounds.JBox,Box.lowerPoint,scale]
  have u : OrdinaryBounds.JBox.upperPoint<(1/5:ℝ) := by
    norm_num [OrdinaryBounds.JBox,Box.upperPoint,scale]
  exact ⟨l.trans_le e.1,e.2.trans_lt u⟩

private theorem k_interval {k : ℝ} (h : OrdinaryBounds.KBox.covers k) : 3/2<k ∧ k<8/5 := by
  have e := (OrdinaryBounds.KBox.covers_iff _).1 h
  have l : (3/2:ℝ)<OrdinaryBounds.KBox.lowerPoint := by
    norm_num [OrdinaryBounds.KBox,Box.lowerPoint,scale]
  have u : OrdinaryBounds.KBox.upperPoint<(8/5:ℝ) := by
    norm_num [OrdinaryBounds.KBox,Box.upperPoint,scale]
  exact ⟨l.trans_le e.1,e.2.trans_lt u⟩

private theorem l_interval {l : ℝ} (h : OrdinaryBounds.LBox.covers l) : 2<l ∧ l<21/10 := by
  have e := (OrdinaryBounds.LBox.covers_iff _).1 h
  have lo : (2:ℝ)<OrdinaryBounds.LBox.lowerPoint := by
    norm_num [OrdinaryBounds.LBox,Box.lowerPoint,scale]
  have hi : OrdinaryBounds.LBox.upperPoint<(21/10:ℝ) := by
    norm_num [OrdinaryBounds.LBox,Box.upperPoint,scale]
  exact ⟨lo.trans_le e.1,e.2.trans_lt hi⟩

private theorem pencil_of_S (x : Contact.Inputs) (d : Contact.Sweep.Domain x)
    (aRoot : (RootPrefix.QZ x.z).eval x.a=0) (u : ℝ) (nu1 : u≠1) (nua : u≠x.a) :
    (Jacobi.pencil x.z).eval (x.z*u)=0 ↔ (S x).eval u=0 := by
  have z := z_actual_bounds x d
  obtain ⟨z0,_,j4,_,_⟩ := Jacobi.interval_guards z.1 z.2
  let w := asPrefix x
  have v : RootPrefix.v62 w≠0 := by
    rw [RootPrefix.clock_leader]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ z0.ne')) j4.ne'
  have qval : RootPrefix.Q w=RootPrefix.QZ x.z := rfl
  have atA : (RootPrefix.Q w).eval w.a=0 := by rw [qval]; exact aRoot
  have e := RootPrefix.clock_source w u v
  rw [RootPrefix.ordinary_factor_eval w atA] at e
  change (Jacobi.pencil x.z).eval (x.z*u)=(u-1)*RootPrefix.v62 w*((u-x.a)*(S x).eval u) at e
  rw [e]
  constructor
  · intro zero
    exact (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr nu1) v))).resolve_left (sub_ne_zero.mpr nua)
  · intro zero
    rw [zero,mul_zero,mul_zero]

/-- The three unknown ordinary clocks, with their actual exact isolating
boxes. The fourth ordinary clock is the fixed physical X=1. -/
structure OrdinaryNodes (x : Contact.Inputs) where
  j : ℝ
  k : ℝ
  l : ℝ
  jBox : OrdinaryBounds.JBox.covers j
  kBox : OrdinaryBounds.KBox.covers k
  lBox : OrdinaryBounds.LBox.covers l
  Sj : (S x).eval j=0
  Sk : (S x).eval k=0
  Sl : (S x).eval l=0

theorem exists_ordinary_nodes (x : Contact.Inputs) (d : Contact.Sweep.Domain x)
    (aRoot : (RootPrefix.QZ x.z).eval x.a=0) : Nonempty (OrdinaryNodes x) := by
  let f := fun u : ℝ => (Jacobi.pencil x.z).eval (x.z*u)
  have cf : Continuous f := (Jacobi.pencil x.z).continuous.comp (continuous_const.mul continuous_id)
  have ab := a_actual_bounds x d
  obtain ⟨j,JB,jr⟩ := exists_sign_root f cf OrdinaryBounds.JBox (by decide +kernel)
    (mul_neg_of_neg_of_pos (OrdinaryBounds.JLow.sign d) (OrdinaryBounds.JHigh.sign d))
  obtain ⟨k,KB,kr⟩ := exists_sign_root f cf OrdinaryBounds.KBox (by decide +kernel)
    (mul_neg_of_pos_of_neg (OrdinaryBounds.KLow.sign d) (OrdinaryBounds.KHigh.sign d))
  obtain ⟨l,LB,lr⟩ := exists_sign_root f cf OrdinaryBounds.LBox (by decide +kernel)
    (mul_neg_of_neg_of_pos (OrdinaryBounds.LLow.sign d) (OrdinaryBounds.LHigh.sign d))
  have jl := j_interval JB
  have kl := k_interval KB
  have ll := l_interval LB
  exact ⟨⟨j,k,l,JB,KB,LB,
    (pencil_of_S x d aRoot j (by linarith [jl.2]) (by linarith [jl.2,ab.1])).mp jr,
    (pencil_of_S x d aRoot k (by linarith [kl.1]) (by linarith [kl.1,ab.2])).mp kr,
    (pencil_of_S x d aRoot l (by linarith [ll.1]) (by linarith [ll.1,ab.2])).mp lr⟩⟩

namespace OrdinaryNodes

variable {x : Contact.Inputs} (n : OrdinaryNodes x)

def samples : Fin 4→ℝ := ![n.j,n.k,n.l,1]

theorem samples_class : ∀ i, n.samples i=1 ∨ (S x).eval (n.samples i)=0 := by
  intro i
  fin_cases i
  · exact Or.inr n.Sj
  · exact Or.inr n.Sk
  · exact Or.inr n.Sl
  · exact Or.inl rfl

theorem samples_nonzero : ∀ i, n.samples i≠0 := by
  intro i
  have hj : n.j≠0 := by linarith [(j_interval n.jBox).1]
  have hk : n.k≠0 := by linarith [(k_interval n.kBox).1]
  have hl : n.l≠0 := by linarith [(l_interval n.lBox).1]
  fin_cases i
  · exact hj
  · exact hk
  · exact hl
  · norm_num [samples]

theorem samples_inj : Function.Injective n.samples := by
  intro i j h
  have hj := j_interval n.jBox
  have hk := k_interval n.kBox
  have hl := l_interval n.lBox
  fin_cases i <;> fin_cases j <;> first | rfl |
    simp only [samples,Matrix.cons_val_zero',Matrix.cons_val_succ'] at h
    exfalso
    linarith only [h,hj.1,hj.2,hk.1,hk.2,hl.1,hl.2]

include n in
theorem second_surplus_exact (d : Contact.Sweep.Domain x)
    (cond : (RootPrefix.PZA x.z x.a).eval x.p=0)
    (first : (RootPrefix.FZAP x.z x.a x.p).eval x.r=0)
    (mark : Contact.value x=0) : (Hmark x).eval (Contact.secondRootClock x)=0 :=
  actual_second_marker x d cond first mark n.samples n.samples_inj n.samples_nonzero n.samples_class

noncomputable def pureClock : Fin 7→ℝ := ![0,x.z*n.j,x.z*n.k,x.z*n.l,x.z,x.z*x.a,1]

theorem pure_inj (d : Contact.Sweep.Domain x) : Function.Injective n.pureClock := by
  intro i j h
  have hj := j_interval n.jBox
  have hk := k_interval n.kBox
  have hl := l_interval n.lBox
  have za := a_actual_bounds x d
  have z := z_actual_bounds x d
  have p : 0<x.z := by linarith [z.1]
  have o : 0<x.z*n.j := mul_pos p (by linarith [hj.1])
  have a : x.z*n.j<x.z*x.a := mul_lt_mul_of_pos_left (by linarith [hj.2,za.1]) p
  have b : x.z*x.a<x.z := (mul_lt_mul_of_pos_left (by linarith [za.2] : x.a<1) p).trans_eq (mul_one _)
  have c : x.z<x.z*n.k := (mul_one _).symm.trans_lt (mul_lt_mul_of_pos_left (by linarith [hk.1] : 1<n.k) p)
  have e : x.z*n.k<x.z*n.l := mul_lt_mul_of_pos_left (by linarith [hk.2,hl.1]) p
  have f : x.z*n.l<1 := (mul_lt_mul_of_pos_left hl.2 p).trans (by linarith [z.2])
  fin_cases i <;> fin_cases j <;> first | rfl |
    simp only [pureClock,Matrix.cons_val_zero',Matrix.cons_val_succ'] at h
    exfalso
    linarith only [h,o,a,b,c,e,f]

private theorem a_pencil (d : Contact.Sweep.Domain x)
    (aRoot : (RootPrefix.QZ x.z).eval x.a=0) : (Jacobi.pencil x.z).eval (x.z*x.a)=0 := by
  have z := z_actual_bounds x d
  obtain ⟨z0,_,j4,_,_⟩ := Jacobi.interval_guards z.1 z.2
  let w := asPrefix x
  have v : RootPrefix.v62 w≠0 := by
    rw [RootPrefix.clock_leader]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ z0.ne')) j4.ne'
  have e := RootPrefix.clock_source w x.a v
  change (Jacobi.pencil x.z).eval (x.z*x.a)=(x.a-1)*RootPrefix.v62 w*(RootPrefix.QZ x.z).eval x.a at e
  rw [aRoot,mul_zero] at e
  exact e

private theorem pure_roots (d : Contact.Sweep.Domain x) (aRoot : (RootPrefix.QZ x.z).eval x.a=0) :
    ∀ i : Fin 5, (Jacobi.pencil x.z).eval (n.pureClock i.succ.castSucc)=0 := by
  intro i
  have ab := a_actual_bounds x d
  have jb := j_interval n.jBox
  have kb := k_interval n.kBox
  have lb := l_interval n.lBox
  fin_cases i
  · exact (pencil_of_S x d aRoot n.j (by linarith [jb.2]) (by linarith [jb.2,ab.1])).mpr n.Sj
  · exact (pencil_of_S x d aRoot n.k (by linarith [kb.1]) (by linarith [kb.1,ab.2])).mpr n.Sk
  · exact (pencil_of_S x d aRoot n.l (by linarith [lb.1]) (by linarith [lb.1,ab.2])).mpr n.Sl
  · change (Jacobi.pencil x.z).eval x.z=0
    simp [Jacobi.pencil,mul_comm]
  · exact a_pencil d aRoot

theorem pure_nodal (d : Contact.Sweep.Domain x) (aRoot : (RootPrefix.QZ x.z).eval x.a=0) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree=7 ∧ (∀ j, P.eval (n.pureClock j)=0) ∧
      ∃ s : ℝ, P=C s*Jacobi.weight*Jacobi.pencil x.z := by
  have z := z_actual_bounds x d
  exact Jacobi.real_pure_nodal z.1 z.2 n.pureClock (n.pure_inj d) rfl rfl (n.pure_roots d aRoot)

end OrdinaryNodes

/-- Unconditional exact projected source with actual ordinary clocks
and its second surplus marker. It is still prior to matrix assembly. -/
theorem exists_marked_real_ordinary_source :
    ∃ x : Contact.Inputs, ∃ n : OrdinaryNodes x,
      x.z∈Ioo Contact.zLeft Contact.zRight ∧ Contact.Sweep.Domain x ∧
      (RootPrefix.QZ x.z).eval x.a=0 ∧ (RootPrefix.PZA x.z x.a).eval x.p=0 ∧
      (RootPrefix.FZAP x.z x.a x.p).eval x.r=0 ∧ Contact.value x=0 ∧
      (Contact.Gamma x).eval x.r=0 ∧ (Contact.Gamma x).eval (Contact.secondRootClock x)=0 ∧
      (Contact.Gamma x).eval (Contact.thirdRootClock x)=0 ∧ (Hmark x).eval (Contact.secondRootClock x)=0 := by
  obtain ⟨x,hz,d,a,p,r,mark,gr,gs,gt⟩ := RootPrefix.exists_real_projected_tuple
  obtain ⟨n⟩ := exists_ordinary_nodes x d a
  exact ⟨x,n,hz,d,a,p,r,mark,gr,gs,gt,n.second_surplus_exact d p r mark⟩

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.exists_marked_real_ordinary_source
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.OrdinaryNodes.pure_nodal
