module
public import RKCert.ReviewedNative.Chronological.GroupMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K F : Type*} [Field K] [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

/-- The initial group's squared root scale can be used instead of
the actual visible population, to relative error at most 1/h. -/
theorem group_population_le (p g j G h s : ℕ) (hs : s=Nat.sqrt (visiblePop p g))
    (hG : G≤s) (hh : 3*h≤s) (hj : g≤j) (hj' : j≤g+G) :
    h*visiblePop p j≤(h+1)*s^2 := by
  have hpop := (visiblePop_lipschitz p g j hj).2
  have hsq := Nat.lt_succ_sqrt (visiblePop p g)
  rw [←hs] at hsq
  have he : (s+1)*(s+1)=s^2+2*s+1 := by ring
  rw [he] at hsq
  have hm : visiblePop p j≤s^2+3*s := by omega
  calc
    _≤h*(s^2+3*s) := Nat.mul_le_mul_left _ hm
    _≤_ := by
      have h' := Nat.mul_le_mul_right s hh
      nlinarith only [h']

theorem group_population_lower (p g j G h s : ℕ) (hs : s=Nat.sqrt (visiblePop p g))
    (hG : G≤s) (hh : h+1≤s) (hj : g≤j) (hj' : j≤g+G) :
    h*h≤visiblePop p j := by
  have hc := (group_root_close p g j G hj hj' (hs ▸ hG)).2
  have hs' := Nat.sqrt_le (visiblePop p j)
  rw [←hs] at hc
  exact (Nat.mul_le_mul (by omega : h≤Nat.sqrt (visiblePop p j)) (by omega : h≤Nat.sqrt (visiblePop p j))).trans hs'

/-- The one-grade U contribution normalized by its actual active population. -/
def normalizedGradeU (D V : ℕ→Submodule K (Fin n→K)) {q : ℕ}
    (L : Fin q→ℕ) (R : ℕ) (η S : F) (j : ℕ) : F :=
  (∑ i∈activePositions (D j) (V j),
    (markImbalance D V j (i.val+1):F)/rankWeight D V L R η S j i)/
      ((activePositions (D j) (V j)).card:F)

theorem normalizedGradeU_nonneg (D V : ℕ→Submodule K (Fin n→K)) {q : ℕ}
    (L : Fin q→ℕ) (R : ℕ) (η S : F) (hη : 0<η) (hS : 0≤S) (j : ℕ) :
    0≤normalizedGradeU D V L R η S j := by
  unfold normalizedGradeU
  exact div_nonneg (Finset.sum_nonneg (fun i _=>div_nonneg (Nat.cast_nonneg _)
       (rankWeight_pos D V L R η S hη hS j i).le)) (Nat.cast_nonneg _)

/-- A single retained-grade U sum is bounded by the normalized one
times the population ratio. -/
theorem grade_U_le_normalized {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b)
    (j h s : ℕ) (hj : j<p) (hh : 0<h) (hs : 0<s) (hpop : h*visiblePop p j≤(h+1)*s^2)
    {q : ℕ} (L : Fin q→ℕ) (R : ℕ) (η S : F) (hη : 0<η) (hS : 0≤S) :
    let D := paidWordDefect A b p
    let V := acWordSpace A
    (∑ i∈activePositions (D j) (V j),
      (markImbalance D V j (i.val+1):F)/((s:F)^2*rankWeight D V L R η S j i))≤
       (1+1/(h:F))*normalizedGradeU D V L R η S j := by
  let D := paidWordDefect A b p
  let V := acWordSpace A
  let d := (activePositions (D j) (V j)).card
  let f := fun i : Fin n=>(markImbalance D V j (i.val+1):F)/rankWeight D V L R η S j i
  have hcard : d=visiblePop p j := paidWord_active_card hord j hj
  have hd : 0<d := by rw [hcard]; unfold visiblePop; omega
  have hhp : 0<(h:F) := Nat.cast_pos.mpr hh
  have hsp : 0<(s:F) := Nat.cast_pos.mpr hs
  have hdp : 0<(d:F) := Nat.cast_pos.mpr hd
  have hpop' : (h:F)*(d:F)≤((h:F)+1)*(s:F)^2 := by rw [hcard]; exact_mod_cast hpop
  have hr : (d:F)/(s:F)^2≤1+1/(h:F) := by
    rw [show 1+1/(h:F)=((h:F)+1)/(h:F) by field_simp]
    apply (div_le_div_iff₀ (sq_pos_of_pos hsp) hhp).mpr
    simpa only [mul_comm (d:F)] using hpop'
  have hn : 0≤∑ i∈activePositions (D j) (V j),f i :=
    Finset.sum_nonneg (fun i _=>div_nonneg (Nat.cast_nonneg _) (rankWeight_pos D V L R η S hη hS j i).le)
  change (∑ i∈activePositions (D j) (V j),(markImbalance D V j (i.val+1):F)/((s:F)^2*rankWeight D V L R η S j i))≤_
  have he : (∑ i∈activePositions (D j) (V j),(markImbalance D V j (i.val+1):F)/((s:F)^2*rankWeight D V L R η S j i))=
      (∑ i∈activePositions (D j) (V j),f i)/(s:F)^2 := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev,Finset.sum_mul, f]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  change (∑ i∈activePositions (D j) (V j),f i)/(s:F)^2≤(1+1/(h:F))*((∑ i∈activePositions (D j) (V j),f i)/(d:F))
  calc
    _=((d:F)/(s:F)^2)*((∑ i∈activePositions (D j) (V j),f i)/(d:F)) := by field_simp
    _≤_ := mul_le_mul_of_nonneg_right hr (div_nonneg hn hdp.le)

/-- The global U contribution with the actual grade normalization.
All birth marks are used in the smoothing denominator, even if only
a subset of grades is retained in the summation. -/
theorem paidWord_normalized_U_sum {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b)
    (hp : 0<p) (h : ℕ) (hh : 0<h) (S : F) (hS : 0<S)
    (J : Finset (Fin (p-1))) (L : Fin (p-1)→ℕ) (N R : ℕ)
    (hN : N=h*h*R) (hR : 0<R) (hL : ∀ j,visiblePop p j.val*L j=N)
    (hsmall : ∀ j∈J,L j≤R)
    (hM : (Fintype.card (MarkAtom (paidWordDefect A b p) (acWordSpace A) 0 (p-1)):F)≤2*S) :
    let D := paidWordDefect A b p
    let V := acWordSpace A
    (∑ j∈J,normalizedGradeU D V L R (1/(h:F)) S j.val)≤
      (h:F)*(J.card:F)+S*(1+14/(h:F)) := by
  let D := paidWordDefect A b p
  let V := acWordSpace A
  let q := p-1
  let r := markMeshRank D V 0 q L
  let η := 1/(h:F)
  let d := fun j : Fin q=>(activePositions (D j.val) (V j.val)).card
  let x := fun j : Fin q=>fun i : Fin n=>prefixActive (activePositions (D j.val) (V j.val)) (i.val+1)*L j
  let w := fun j : Fin q=>fun i : Fin n=>rankWeight D V L R η S j.val i
  let M := Fintype.card (MarkAtom D V 0 q)
  have hhp : 0<(h:F) := Nat.cast_pos.mpr hh
  have hη : 0<η := one_div_pos.mpr hhp
  have hn : 0<N := hN.symm ▸ Nat.mul_pos (Nat.mul_pos hh hh) hR
  have hN' : (N:F)=(h:F)*(h:F)*(R:F) := by exact_mod_cast hN
  have hRp : 0<(R:F) := Nat.cast_pos.mpr hR
  have hcard (j : Fin q) : d j=visiblePop p j.val := paidWord_active_card hord j.val (by have := j.isLt; omega)
  have hd (j : Fin q) : 0<d j := by rw [hcard]; unfold visiblePop; have := j.isLt; omega
  have hNmesh (j : Fin q) : (activePositions (D (0+j.val)) (V (0+j.val))).card*L j=N := by
    simp only [zero_add]
    change d j*L j=N
    rw [hcard]
    exact hL j
  have hsm := paidWord_kept_mark_smoothing hord 0 q (by dsimp [q]; omega) J L N R (R+R)
    hNmesh hsmall hn η S hη hS
  simp only [zero_add] at hsm
  change (∑ j∈J,(∑ i∈activePositions (D j.val) (V j.val),
    ((markImbalance D V j.val (i.val+1)-1:ℕ):F)/(η*S+((min (outerLeftMarks r (R+R) (x j i)).card
        (outerRightMarks r (R+R) (x j i)).card:ℕ):F)))/(d j:F))≤
    1+((2*(R+R+R)+1:ℕ):F)*(M:F)/(η*S*(N:F)) at hsm
  have hw (j : Fin q) (i : Fin n) : w j i*S=
      η*S+((min (outerLeftMarks r (R+R) (x j i)).card (outerRightMarks r (R+R) (x j i)).card:ℕ):F) := by
    change rankWeight D V L R η S j.val i*S=_
    rw [rankWeight,meshPrefix_eq D V L _ _ j.isLt]
    unfold meshWeight
    change (η+((min (outerLeftMarks r (R+R) (x j i)).card (outerRightMarks r (R+R) (x j i)).card:ℕ):F)/S)*S=_
    field_simp <;> ring
  simp only [←hw] at hsm
  let extra := fun j : Fin q=>(∑ i∈activePositions (D j.val) (V j.val),
    ((markImbalance D V j.val (i.val+1)-1:ℕ):F)/w j i)/(d j:F)
  have hsm' : (∑ j∈J,extra j)≤S*(1+((2*(R+R+R)+1:ℕ):F)*(M:F)/(η*S*(N:F))) := by
    have he : (∑ j∈J,(∑ i∈activePositions (D j.val) (V j.val),
      ((markImbalance D V j.val (i.val+1)-1:ℕ):F)/(w j i*S))/(d j:F))=(∑ j∈J,extra j)/S := by
      simp only [extra,div_eq_mul_inv,_root_.mul_inv_rev,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he] at hsm
    exact (div_le_iff₀ hS).mp hsm |>.trans_eq (mul_comm _ _)
  have hratio : ((2*(R+R+R)+1:ℕ):F)*(M:F)/(η*S*(N:F))≤14/(h:F) := by
    have hM' : (M:F)≤2*S := hM
    have hR1 : (1:F)≤R := by exact_mod_cast hR
    have hc : ((2*(R+R+R)+1:ℕ):F)≤7*(R:F) := by push_cast; linarith
    have hden : η*S*(N:F)=S*(h:F)*(R:F) := by rw [hN']; dsimp [η]; field_simp <;> ring
    rw [hden]
    apply (div_le_div_iff₀ (mul_pos (mul_pos hS hhp) hRp) hhp).mpr
    have hm := mul_le_mul hc hM' (Nat.cast_nonneg M) (by positivity : 0≤7*(R:F))
    have hm' := mul_le_mul_of_nonneg_right hm hhp.le
    nlinarith only [hm']
  have hg (j : Fin q) : normalizedGradeU D V L R η S j.val≤(h:F)+extra j := by
    have hdp : 0<(d j:F) := Nat.cast_pos.mpr (hd j)
    have he (i : Fin n) : (markImbalance D V j.val (i.val+1):F)/w j i≤
        (h:F)+((markImbalance D V j.val (i.val+1)-1:ℕ):F)/w j i := by
      have hwpos : 0<w j i := rankWeight_pos D V L R η S hη hS.le _ _
      have hwle : η≤w j i := meshWeight_lower _ _ _ _ _ hS.le
      have hwprod : (1:F)≤(h:F)*w j i := by
        have he := mul_le_mul_of_nonneg_left hwle hhp.le
        have he' : (h:F)*η=1 := by dsimp [η]; field_simp
        rwa [he'] at he
      apply (div_le_iff₀ hwpos).mpr
      rw [add_mul,div_mul_cancel₀ _ hwpos.ne']
      have hn' : (markImbalance D V j.val (i.val+1):F)≤1+((markImbalance D V j.val (i.val+1)-1:ℕ):F) := by exact_mod_cast (show markImbalance D V j.val (i.val+1)≤1+(markImbalance D V j.val (i.val+1)-1) by omega)
      linarith
    have hsum := Finset.sum_le_sum (s:=activePositions (D j.val) (V j.val)) (fun i _=>he i)
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hsum
    change _≤(d j:F)*(h:F)+_ at hsum
    change (∑ i∈activePositions (D j.val) (V j.val), (markImbalance D V j.val (i.val+1):F)/w j i)/(d j:F)≤_
    refine (div_le_div_of_nonneg_right hsum hdp.le).trans_eq ?_
    rw [add_div]
    dsimp [extra]
    congr 1
    field_simp
  have hz := Finset.sum_le_sum (s:=J) (fun j _=>hg j)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hz
  change (∑ j∈J,normalizedGradeU D V L R η S j.val)≤_
  refine hz.trans ?_
  rw [mul_comm (J.card:F)]
  exact add_le_add_right (hsm'.trans (mul_le_mul_of_nonneg_left (add_le_add_right hratio 1) hS.le)) _

end
end RKResearch.Certified.Graded.Chronological
