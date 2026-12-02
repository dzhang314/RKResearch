module

public import ERKLastTwoPairFoldAdjoint
public import RKCert.ReviewedNative.ReverseFlag

@[expose] public section

/-! # Full physical pair geometry gives exact prefix order and adjoint defects -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n p g : ℕ}
variable {A : Matrix (Fin (n+2)) (Fin (n+2)) K} {b : Fin (n+2) → K}

def terminalPairContrast (i : Fin (n+2)) (j : Fin n) : Fin (n+2) → K :=
  coordinate i - coordinate (pairIn j)

private theorem contrast_read (i : Fin (n+2)) (j : Fin n) (v : Fin (n+2) → K) :
    row (terminalPairContrast i j) v = v i - v (pairIn j) := by
  rw [row_apply,dotProduct_comm,←row_apply,terminalPairContrast,map_sub,row_coordinate,row_coordinate]

private theorem row_smul_add (a d : K) (u w v : Fin (n+2) → K) :
    row (a • u+d • w) v = a*row u v+d*row w v := by
  simp only [row_apply,add_dotProduct,smul_dotProduct,smul_eq_mul]

private theorem terminalPairCopy_paid
    (x z : Fin n)
    (shape : annih (treeSpace A g) =
      K ∙ terminalPairContrast (pairLast n) x ⊔ K ∙ terminalPairContrast (pairPenult n) z)
    (v : Fin n → K) : terminalPairCopy x z v ∈ treeSpace A g := by
  rw [←annih_annih (treeSpace A g)]
  apply mem_annih.mpr
  intro a ha
  rw [shape] at ha
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [row_apply,dotProduct_comm,←row_apply,row_smul_add,contrast_read,contrast_read,
    terminalPairCopy_last,terminalPairCopy_penult,
    terminalPairCopy_left,terminalPairCopy_left,sub_self,sub_self,mul_zero,mul_zero,add_zero]

private theorem pair_fold_zero (x z : Fin n)
    (shape : annih (treeSpace A g) =
      K ∙ terminalPairContrast (pairLast n) x ⊔ K ∙ terminalPairContrast (pairPenult n) z)
    {u : Fin (n+2) → K} (hu : u∈annih (treeSpace A g)) :
    terminalPairFold x z u = 0 := by
  funext i
  change terminalPairFold x z u i = 0
  rw [←row_coordinate (terminalPairFold x z u) i,terminalPairFold_read]
  exact mem_annih.mp hu _ (terminalPairCopy_paid x z shape _)

private theorem pair_paid_aliases (x z : Fin n)
    (shape : annih (treeSpace A g) =
      K ∙ terminalPairContrast (pairLast n) x ⊔ K ∙ terminalPairContrast (pairPenult n) z)
    {v : Fin (n+2) → K} (hv : v∈treeSpace A g) :
    v (pairLast n)=v (pairIn x) ∧ v (pairPenult n)=v (pairIn z) := by
  have hx : terminalPairContrast (K:=K) (pairLast n) x ∈ annih (treeSpace A g) := by
    rw [shape]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hz : terminalPairContrast (K:=K) (pairPenult n) z ∈ annih (treeSpace A g) := by
    rw [shape]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have a := mem_annih.mp hx v hv
  have c := mem_annih.mp hz v hv
  rw [contrast_read] at a c
  exact ⟨sub_eq_zero.mp a,sub_eq_zero.mp c⟩

/-- With exactly the two pair contrasts at grade p−3, the true prefix
has order p−2. Both paid reflected adjoints of the prefix are scalar
multiples of the same strict penultimate contrast after advance.
The formula is over a field with no ordering/characteristic assumption. -/
theorem terminalPairFold_paid_order_and_reverse
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b) (enough : 4≤p)
    (x z : Fin n)
    (shape : annih (treeSpace A (p-3)) =
      K ∙ terminalPairContrast (pairLast n) x ⊔ K ∙ terminalPairContrast (pairPenult n) z)
    (live : firstSeed A b (pairLast n)≠0) :
    let B := pairPrefix A
    let w := terminalPairFold x z b
    let η := terminalPairAdvance A x z (pairPenult n) z
    let r := firstSeed A b
    HasOrder (p-2) B w ∧
      ∀ k : ℕ, k≤1 → reflectedStageRow B w k =
        -(((k+1:ℕ):K) * (reflectedStageWeight A b k (pairPenult n) -
          reflectedStageWeight A b k (pairLast n) *
            (r (pairPenult n) / r (pairLast n)))) • η := by
  let B := pairPrefix A
  let w := terminalPairFold x z b
  let η := terminalPairAdvance A x z (pairPenult n) z
  let Θ := terminalPairAdvance A x z (pairLast n) x
  let r := firstSeed A b
  have paid : r∈annih (treeSpace A (p-2)) :=
    reflectedStageRow_annih ho (p-2) 0 (by omega)
  have r0 : terminalPairFold x z r=0 :=
    pair_fold_zero x z shape (annih_antitone (treeSpace_mono A (by omega)) paid)
  have rA : Aᵀ *ᵥ r∈annih (treeSpace A (p-3)) := by
    apply mem_annih.mpr
    intro v hv
    have higher : A*ᵥv∈treeSpace A (p-2) :=
      treeSpace_mono A (by omega : p-3+1≤p-2) (mat_treeSpace A (p-3) hv)
    have h := mem_annih.mp paid _ higher
    simp only [row_apply,Matrix.mulVec_transpose,Matrix.dotProduct_mulVec] at h ⊢
    exact h
  have sum0 : r (pairPenult n) • η+r (pairLast n) • Θ=0 := by
    have h := terminalPairFold_transpose strict x z r
    rw [r0,Matrix.mulVec_zero,zero_add,pair_fold_zero x z shape rA] at h
    exact h.symm
  have relation : Θ = (-(r (pairPenult n)/r (pairLast n))) • η := by
    funext i
    have h : r (pairPenult n)*η i + r (pairLast n)*Θ i = 0 := congrFun sum0 i
    have f : Θ i = -(r (pairPenult n)*η i)/r (pairLast n) := by
      apply (eq_div_iff live).mpr
      linear_combination h
    change Θ i= (-(r (pairPenult n)/r (pairLast n)))*η i
    rw [f]
    ring
  have cn : nodes A∈treeSpace A (p-3) := by
    have h := Φ_mem_treeSpace A (.leaf ◂ .leaf) (j:=p-3) (by
      change 2≤p-3+1
      omega)
    simpa only [Φ,one_mul] using h
  obtain ⟨cx,cz⟩ := pair_paid_aliases x z shape cn
  constructor
  · apply terminalPairFold_hasOrder x z strict ho (by omega)
    · intro t ht
      exact (pair_paid_aliases x z shape (Φ_mem_treeSpace A t (by omega))).1
    · intro t ht
      exact (pair_paid_aliases x z shape (Φ_mem_treeSpace A t (by omega))).2
  · intro k hk
    have pk : reflectedStageRow A b k ∈ annih (treeSpace A (p-3)) :=
      reflectedStageRow_annih ho (p-3) k (by omega)
    have h := terminalPairFold_reflectedStageRow strict x z b cx cz k
    rw [pair_fold_zero x z shape pk] at h
    change 0 = reflectedStageRow B w k + ((k+1:ℕ):K) •
      (reflectedStageWeight A b k (pairPenult n) • η +
        reflectedStageWeight A b k (pairLast n) • Θ) at h
    rw [relation] at h
    funext i
    have e := congrFun h i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e ⊢
    linear_combination -e

/-- The same original pair geometry gives the complete output defect one
more size up, before deciding how a strict repair is possible. -/
theorem terminalPairFold_paid_next_error
    (ho : HasOrder p A b) (enough : 3≤p) (x z : Fin n)
    (shape : annih (treeSpace A (p-3)) =
      K ∙ terminalPairContrast (pairLast n) x ⊔ K ∙ terminalPairContrast (pairPenult n) z)
    (live : firstSeed A b (pairLast n)≠0)
    {v : Fin (n+2) → K} (hv : v∈treeSpace A (p-2)) :
    let r := firstSeed A b
    row b v - row (terminalPairFold x z b) (prefixRestrict (pairPrefixBound n) v) =
      (b (pairPenult n) - b (pairLast n)*(r (pairPenult n)/r (pairLast n))) *
        (v (pairPenult n)-v (pairIn z)) := by
  let r := firstSeed A b
  have paid : r∈annih (treeSpace A (p-2)) :=
    reflectedStageRow_annih ho (p-2) 0 (by omega)
  have r0 : terminalPairFold x z r=0 :=
    pair_fold_zero x z shape (annih_antitone (treeSpace_mono A (by omega)) paid)
  have h := terminalPairFold_error x z r v
  rw [mem_annih.mp paid v hv,r0,row_apply,zero_dotProduct,sub_zero] at h
  have e : v (pairLast n)-v (pairIn x) =
      -(r (pairPenult n)*(v (pairPenult n)-v (pairIn z)))/r (pairLast n) := by
    apply (eq_div_iff live).mpr
    linear_combination -h
  rw [terminalPairFold_error,e]
  ring

#print axioms terminalPairFold_paid_order_and_reverse
#print axioms terminalPairFold_paid_next_error

end
end RKResearch.Certified.Graded.Reverse
