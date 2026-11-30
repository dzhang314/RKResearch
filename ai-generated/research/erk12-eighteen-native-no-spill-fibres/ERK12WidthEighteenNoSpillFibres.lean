module
public import ERK12WidthEighteenReverseBand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The precise one-way live projection premise needed in the
suffix argument. Choosing reflected rather than ordinary clock
spread does not change its span. -/
def NoLivingSpill (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) : Prop :=
  ∀ v∈zeroSpace A 6,∃ u∈zeroSpace A 5,∃ w∈zeroSpace A 5,
    diag b v=diag b (u+diag (reflectedClock A) w)

variable [CharZero K]

/-- Every living grade-six pure read in the no-spill case is in the
actual full weighted polynomial range of the original quadratic h. -/
theorem actual_noSpill_pure_h_range
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (no : NoLivingSpill A b) {v : Fin 18→K} (hv : v∈zeroSpace A 6) :
    diag b v∈(weightedEval (reflectedClock A) (quadraticSeed A b)).range := by
  let Y := diag (reflectedClock A)
  let W := (weightedEval (reflectedClock A) (quadraticSeed A b)).range
  have whole := (actual_sharp_reverse_h_band ha ho f6).2.1
  have a (u : Fin 18→K) (up : u∈zeroSpace A 5) : diag b u∈W := by
    have h := paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem up)
    rw [whole] at h
    obtain ⟨P,_,e⟩ := mem_weightedBand.mp h
    exact ⟨P,e⟩
  obtain ⟨u,hu,w,hw,e⟩ := no v hv
  have commute : diag b (Y w)=Y (diag b w) := by
    ext i
    simp only [Y,diag_apply]
    ring
  change diag b v∈W
  rw [e,map_add,commute]
  exact W.add_mem (a u hu) (weighted_range_clock _ _ (a w hw))

omit [CharZero K] in
private theorem coefficient_values_equal {i j : Fin 18}
    (same : reflectedClock A j=reflectedClock A i) (a : Fin 7→K) :
    coeffEval A 6 a j=coeffEval A 6 a i := by
  change (1:K)-nodes A j=1-nodes A i at same
  have cc : nodes A j=nodes A i := by linear_combination -same
  simp only [coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normTree_clockTree,cc]

/-- In each true physical fibre E6 has the two living features
1 and h/b. The second coefficient is forced zero in the presence
of any h-active raw peer at the same numerical clock. -/
theorem actual_noSpill_live_fibre_model
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (no : NoLivingSpill A b) {v : Fin 18→K} (hv : v∈treeSpace A 6) (i : Fin 18) :
    ∃ (a : K) (P : K[X]),
      (∀ j,b j≠0 → reflectedClock A j=reflectedClock A i →
        v j=a+P.eval (reflectedClock A i)*(quadraticSeed A b j/b j)) ∧
      (∀ j,b j=0 → reflectedClock A j=reflectedClock A i →
        quadraticSeed A b j≠0 → P.eval (reflectedClock A i)=0) := by
  rw [treeSpace_coeff_sup ho (q:=6) (by decide)] at hv
  obtain ⟨_,⟨co,rfl⟩,f,hf,rep⟩ := Submodule.mem_sup.mp hv
  obtain ⟨P,zero⟩ := actual_noSpill_pure_h_range ha ho f6 no hf
  refine ⟨coeffEval A 6 co i,P,?_,?_⟩
  · intro j bj same
    have hj := congrFun zero j
    rw [weightedEval_apply,diag_apply,same] at hj
    have jf : f j=P.eval (reflectedClock A i)*(quadraticSeed A b j/b j) := by
      rw [←mul_div_assoc]
      apply (eq_div_iff bj).mpr
      rw [mul_comm,←hj]
    rw [←rep,Pi.add_apply,coefficient_values_equal same,jf]
  · intro j bj same hLive
    have j0 := congrFun zero j
    rw [weightedEval_apply,diag_apply,bj,zero_mul,same] at j0
    exact (mul_eq_zero.mp j0).resolve_right hLive

private theorem actual_sharp_equal_peer_reads_false
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {i j : Fin 18} (distinct : i≠j) (same : reflectedClock A j=reflectedClock A i)
    (allEq : ∀ v∈treeSpace A 6,v i=v j) : False := by
  let z := coordinate (K:=K) i-coordinate (K:=K) j
  have ann : z∈annih (treeSpace A 6) := by
    apply mem_annih.mpr
    intro v hv
    rw [row_apply,dotProduct_comm,←row_apply,show z=coordinate i-coordinate j from rfl,
      map_sub,row_coordinate,row_coordinate,allEq v hv,sub_self]
  have loc (k : Fin 18) (off : reflectedClock A k≠reflectedClock A i) : z k=0 := by
    have ni : k≠i := fun e=>off (by rw [e])
    have nj : k≠j := fun e=>off (by rwa [e])
    simp [z,coordinate,ni,nj]
  have elim := congrFun (actual_sharp_no_one_clock_annihilator ha ho f6 ann loc) i
  simp [z,coordinate,distinct] at elim

/-- This is the safe raw/living-collision premise of the local
two-by-two suffix determinant. At a doubled living label every
raw physical peer at that label is necessarily h-silent. -/
theorem actual_noSpill_two_live_raw_silent
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (no : NoLivingSpill A b)
    {i j g : Fin 18} (ij : i≠j) (bi : b i≠0) (bj : b j≠0)
    (same : reflectedClock A j=reflectedClock A i)
    (raw : b g=0) (atRaw : reflectedClock A g=reflectedClock A i) :
    quadraticSeed A b g=0 := by
  by_contra active
  apply actual_sharp_equal_peer_reads_false ha ho f6 ij same
  intro v hv
  obtain ⟨a,P,real,dormant⟩ := actual_noSpill_live_fibre_model ha ho f6 no hv i
  rw [real i bi rfl,real j bj same,dormant g raw atRaw active,zero_mul,zero_mul]

theorem actual_noSpill_two_live_ratio_distinct
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (no : NoLivingSpill A b)
    {i j : Fin 18} (ij : i≠j) (bi : b i≠0) (bj : b j≠0)
    (same : reflectedClock A j=reflectedClock A i) :
    quadraticSeed A b i/b i≠quadraticSeed A b j/b j := by
  intro equal
  apply actual_sharp_equal_peer_reads_false ha ho f6 ij same
  intro v hv
  obtain ⟨a,P,real,_⟩ := actual_noSpill_live_fibre_model ha ho f6 no hv i
  rw [real i bi rfl,real j bj same,equal]

/-- Three unequal physical living peers at one clock would give a
nonzero fibre-local row killing both permitted read features. -/
theorem actual_noSpill_no_three_live_peers
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (no : NoLivingSpill A b) {i j k : Fin 18}
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (bi : b i≠0) (bj : b j≠0) (bk : b k≠0)
    (cj : reflectedClock A j=reflectedClock A i) (ck : reflectedClock A k=reflectedClock A i) :
    False := by
  let r (l : Fin 18) := quadraticSeed A b l/b l
  have gap : r j≠r k :=
    actual_noSpill_two_live_ratio_distinct ha ho f6 no jk bj bk (ck.trans cj.symm)
  let z := (r j-r k)•coordinate (K:=K) i+(r k-r i)•coordinate j+(r i-r j)•coordinate k
  have ann : z∈annih (treeSpace A 6) := by
    apply mem_annih.mpr
    intro v hv
    obtain ⟨a,P,live,_⟩ := actual_noSpill_live_fibre_model ha ho f6 no hv i
    rw [row_apply,dotProduct_comm,←row_apply]
    simp only [z,map_add,map_smul,smul_eq_mul,row_coordinate]
    rw [live i bi rfl,live j bj cj,live k bk ck]
    dsimp only [r]
    ring
  have loc (l : Fin 18) (off : reflectedClock A l≠reflectedClock A i) : z l=0 := by
    have li : l≠i := fun eq=>off (by rw [eq])
    have lj : l≠j := fun eq=>off (by rwa [eq])
    have lk : l≠k := fun eq=>off (by rwa [eq])
    simp [z,coordinate,li,lj,lk]
  have first : z i=r j-r k := by simp [z,coordinate,ij,ik]
  have d := congrFun (actual_sharp_no_one_clock_annihilator ha ho f6 ann loc) i
  rw [first,Pi.zero_apply,sub_eq_zero] at d
  exact gap d

#print axioms actual_noSpill_pure_h_range
#print axioms actual_noSpill_live_fibre_model
#print axioms actual_noSpill_two_live_raw_silent
#print axioms actual_noSpill_two_live_ratio_distinct
#print axioms actual_noSpill_no_three_live_peers

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
