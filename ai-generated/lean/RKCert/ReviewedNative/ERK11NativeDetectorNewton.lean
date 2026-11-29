module
public import RKCert.ReviewedNative.ERK11NativeDetectorFill

@[expose] public section

/-! # Native causal Newton vectors supplied by the exact detector flag -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix Reverse
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b u w : Fin 16→K}
variable {L j : ℕ}

abbrev endCoord (K : Type*) [Field K] : Fin 16→K := coordinate (Fin.last 15)

/-- Ordered monic factors in the reflected clock, built from one actual
late column. Unlike a barycentric solution, this construction requires
no denominator or global interpolation pivot. -/
def detectorNewton (A : Matrix (Fin 16) (Fin 16) K) (u : Fin 16→K) : ℕ→(Fin 16→K)
  | 0 => u
  | j+1 => Ymap A (detectorNewton A u j)-physicalY A (10+j)•detectorNewton A u j

lemma detectorNewton_paid (hv : u∈treeSpace A 5) (j : ℕ) : detectorNewton A u j∈treeSpace A (5+j) := by
  induction j with
  | zero => exact hv
  | succ j ih =>
    change Ymap A (detectorNewton A u j)-physicalY A (10+j)•detectorNewton A u j∈treeSpace A (5+j+1)
    exact (treeSpace A (5+j+1)).sub_mem (Ymap_mem_tree ih)
      ((treeSpace A (5+j+1)).smul_mem _ (treeSpace_mono A (by omega) ih))

lemma detectorNewton_late (lu : LateAt 10 u) (cap : j≤6) : LateAt (10+j) (detectorNewton A u j) := by
  induction j with
  | zero => exact lu
  | succ j ih =>
    exact (ih (by omega)).Y_head (by omega)

lemma detectorNewton_live (cap : L≤5)
    (distinct : Function.Injective (fun a : Fin (L+1)=>reflectedClock A (detectorIndex L cap a)))
    (live : ∀ a : Fin (L+1),u (detectorIndex L cap a)≠0) :
    ∀ j,∀ a : Fin (L+1),j≤a.val → detectorNewton A u j (detectorIndex L cap a)≠0 := by
  intro j
  induction j with
  | zero => exact fun a _=>live a
  | succ j ih =>
    intro a ja
    let t : Fin (L+1) := ⟨j,by have := a.isLt;omega⟩
    have atClock : physicalY A (10+j)=reflectedClock A (detectorIndex L cap t) := by
      rw [physicalY_at A _ (by have :=t.isLt;omega)]
      rfl
    have ne : reflectedClock A (detectorIndex L cap a)≠physicalY A (10+j) := by
      rw [atClock]
      intro e
      have h := congrArg Fin.val (distinct e)
      change a.val=j at h
      omega
    have step : detectorNewton A u (j+1) (detectorIndex L cap a)=
        (reflectedClock A (detectorIndex L cap a)-physicalY A (10+j))*detectorNewton A u j (detectorIndex L cap a) := by
      simp only [detectorNewton,Pi.sub_apply,diag_apply,Pi.smul_apply,smul_eq_mul,sub_mul]
    rw [step]
    exact mul_ne_zero (sub_ne_zero.mpr ne) (ih a (by omega))

set_option maxHeartbeats 2000000 in
/-- One extra zero physical slot in an exact Newton grade kills all
remaining detector coordinates by Vandermonde; no outside stage is
silently allowed to contribute. -/
theorem detector_grade_late_coordinates_zero (cap : L≤5) (jc : j≤L)
    {ℓ ℓ₀ : Fin 16→K} (chart : NativeClockChart A b L ℓ ℓ₀)
    (distinct : Function.Injective (fun a : Fin (L+1)=>reflectedClock A (detectorIndex L cap a)))
    (supp : ∀ i : Fin 16,10+L+1 ≤ i.val → ℓ i=0)
    (detLive : ∀ a,ℓ (detectorIndex L cap a)≠0)
    (hw : w∈gradeBand A b j) (late : LateAt (10+j+1) w) : ∀ a,w (detectorIndex L cap a)=0 := by
  classical
  let y := reflectedClock A
  let D := detectorIndex L cap
  let S := detectorCharges ℓ y w
  let P := Finset.Ico (j+1) (L+1)
  let f (n : ℕ) := physicalY A (10+n)
  have image : S⊆P.image f := by
    intro z hz
    obtain ⟨i,eq,nz⟩:=clockCharge_nonzero_witness (Finset.mem_filter.mp hz).2
    have lo : 10+j+1 ≤ i.val := by
      by_contra no
      exact nz (by rw [late i (by omega),mul_zero])
    have hi : i.val < 10+L+1 := by
      by_contra no
      exact nz (by rw [supp i (by omega),zero_mul])
    let q := i.val-10
    have e : 10+q=i.val := by dsimp [q];omega
    refine Finset.mem_image.mpr ⟨q,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    change physicalY A (10+q)=z
    rw [e,physicalY_at A _ i.isLt]
    exact eq
  have size : S.card≤L-j := by
    have h := (Finset.card_le_card image).trans Finset.card_image_le
    change S.card≤(Finset.Ico (j+1) (L+1)).card at h
    rwa [Nat.card_Ico,show L+1-(j+1)=L-j by omega] at h
  have moments (r : ℕ) (rl : r<L-j) : ∑ z∈S,clockCharge ℓ y w z*z^r=0 := by
    rw [←detectorMoment_grouped]
    exact ((chart.lower j (by omega) w).mp hw).2 r rl
  have van (z : K) : clockCharge ℓ y w z=0 := by
    by_contra nz
    obtain ⟨i,eq,_⟩:=clockCharge_nonzero_witness nz
    have zs : z∈S := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩,nz⟩
    exact nz (detect_with_constant S (clockCharge ℓ y w) (L-j) size moments z zs)
  intro q
  have exactCharge : clockCharge ℓ y w (y (D q))=ℓ (D q)*w (D q) := by
    simp only [clockCharge,row_apply,dotProduct]
    rw [Finset.sum_eq_single (D q)]
    · simp [clockPart]
    · intro i _ ne
      by_cases pre : i.val < 10
      · simp only [clockPart,late i (by omega),ite_self,mul_zero]
      · by_cases out : 10+L+1 ≤ i.val
        · simp only [supp i out,zero_mul]
        · let a : Fin (L+1) := ⟨i.val-10,by omega⟩
          have e : D a=i := Fin.ext (by change 10+(i.val-10)=i.val;omega)
          have c : y i≠y (D q) := by
            rw [←e]
            intro p
            exact ne (e.symm.trans (congrArg D (distinct p)))
          simp only [clockPart,ite_eq_right c,mul_zero]
    · intro bad
      exact (bad (Finset.mem_univ _)).elim
  rw [van] at exactCharge
  exact (mul_eq_zero.mp exactCharge.symm).resolve_left (detLive q)

lemma lastCoord_repr_of_late15 (late : LateAt 15 w) : w=w (Fin.last 15)•endCoord K := by
  ext i
  by_cases ei : i=Fin.last 15
  · subst i
    simp [endCoord,coordinate]
  · have hi : i.val<15 := by
      have ex : i.val≠15 := fun e=>ei (Fin.ext e)
      have := i.isLt
      omega
    have z : endCoord K i=0 := coordinate_last_late i hi
    rw [Pi.smul_apply,z,smul_zero]
    exact late i hi

set_option maxHeartbeats 2200000 in
/-- An actual allowed late vector has only its genuine Newton line and
a possible final coordinate. Which branches can use the extra slot is
proved separately; it is not included in the detector tail. -/
theorem detector_grade_late_line (lo : 4≤L) (cap : L≤5) (jc : j≤L)
    {ℓ ℓ₀ : Fin 16→K} (chart : NativeClockChart A b L ℓ ℓ₀)
    (distinct : Function.Injective (fun a : Fin (L+1)=>reflectedClock A (detectorIndex L cap a)))
    (supp : ∀ i : Fin 16,10+L+1 ≤ i.val → ℓ i=0)
    (detLive : ∀ a,ℓ (detectorIndex L cap a)≠0) (uLive : ∀ a,u (detectorIndex L cap a)≠0)
    (uh : u∈treeSpace A 5) (ul : LateAt 10 u)
    (hw : w∈gradeBand A b j) (late : LateAt (10+j) w) :
    ∃ a e : K,w=a•detectorNewton A u j+e•endCoord K ∧ (L=5 ∨ ℓ₀ (Fin.last 15)≠0 → e=0) := by
  let h : Fin (L+1) := ⟨j,by omega⟩
  let i := detectorIndex L cap h
  let v := detectorNewton A u j
  let a := w i/v i
  let z := w-a•v
  have vlo : LateAt (10+j) v := detectorNewton_late ul (by omega)
  have vlive : v i≠0 := detectorNewton_live cap distinct uLive j h le_rfl
  have zlate : LateAt (10+j+1) z := by
    apply (late.sub (vlo.smul a)).next (by omega)
    change w i-a*v i=0
    rw [show a*v i=w i from div_mul_cancel₀ _ vlive,sub_self]
  have zw : z∈gradeBand A b j := (gradeBand A b j).sub_mem hw
    ((gradeBand A b j).smul_mem a (Submodule.mem_sup_left (detectorNewton_paid uh j)))
  have all := detector_grade_late_coordinates_zero cap jc chart distinct supp detLive zw zlate
  have e15 : LateAt 15 z := by
    intro i hi
    by_cases p : i.val<10
    · exact zlate i (by omega)
    · let q : Fin (L+1) := ⟨i.val-10,by omega⟩
      have eq : detectorIndex L cap q=i := Fin.ext (by change 10+(i.val-10)=i.val;omega)
      rw [←eq]
      exact all q
  let e := z (Fin.last 15)
  have eq : z=e•endCoord K := lastCoord_repr_of_late15 e15
  refine ⟨a,e,?_,?_⟩
  · change w=a•v+e•endCoord K
    rw [←eq]
    dsimp only [z]
    abel
  · intro alt
    rcases alt with full | loc
    · have out := all (Fin.last L)
      have ei : detectorIndex L cap (Fin.last L)=Fin.last 15 := Fin.ext (by change 10+L=15;omega)
      rwa [ei] at out
    · have qc : row ℓ₀ z=0 := by
        by_cases rr : j<L
        · exact ((chart.lower j rr z).mp zw).1
        · have eqj : j=L := by omega
          rw [eqj] at zw
          exact (chart.top z).mp zw
      rw [eq,map_smul,smul_eq_mul,row_coordinate] at qc
      exact (mul_eq_zero.mp qc).resolve_right loc

/-- Native strict causality makes each paid advance a scalar Newton shift,
modulo the literal last coordinate only when the rank-one augmented
case allows that coordinate. -/
theorem detectorNewton_actual_shift (ha : ∀ i j,i≤j→A i j=0) (lo : 4≤L) (cap : L≤5) (lt : j<L)
    {ℓ ℓ₀ : Fin 16→K} (chart : NativeClockChart A b L ℓ ℓ₀)
    (distinct : Function.Injective (fun a : Fin (L+1)=>reflectedClock A (detectorIndex L cap a)))
    (supp : ∀ i : Fin 16,10+L+1 ≤ i.val → ℓ i=0)
    (detLive : ∀ a,ℓ (detectorIndex L cap a)≠0) (uLive : ∀ a,u (detectorIndex L cap a)≠0)
    (uh : u∈treeSpace A 5) (ul : LateAt 10 u) :
    ∃ a e : K,mat A (detectorNewton A u j)=a•detectorNewton A u (j+1)+e•endCoord K ∧
      (L=5 ∨ ℓ₀ (Fin.last 15)≠0 → e=0) := by
  apply detector_grade_late_line lo cap (by omega) chart distinct supp detLive uLive uh ul
  · exact Submodule.mem_sup_left (mat_treeSpace A (5+j) (detectorNewton_paid uh j))
  · exact (detectorNewton_late ul (by omega)).mat ha

end
end RKResearch.Certified.Graded.ERK11BudgetFive
