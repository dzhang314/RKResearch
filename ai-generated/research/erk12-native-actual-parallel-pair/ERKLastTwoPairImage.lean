module

public import ERKLastTwoPairPaid

@[expose] public section

/-! # The exact physical paired image and its clock eigenvectors -/
namespace RKResearch.Certified.Graded.Reverse
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] {n g : ℕ}
variable {A : Matrix (Fin (n+2)) (Fin (n+2)) K}

private theorem pair_contrast_read (i : Fin (n+2)) (j : Fin n) (v : Fin (n+2) → K) :
    row (terminalPairContrast i j) v=v i-v (pairIn j) := by
  rw [row_apply,dotProduct_comm,←row_apply,terminalPairContrast,map_sub,row_coordinate,row_coordinate]

/-- A stage vector belongs to the real paid space exactly when it agrees
on the two given physical pairs; there is no third numerical relation. -/
theorem terminalPairShape_iff {x z : Fin n}
    (shape : annih (treeSpace A g) =
      K ∙ terminalPairContrast (pairLast n) x ⊔ K ∙ terminalPairContrast (pairPenult n) z)
    (v : Fin (n+2) → K) :
    v∈treeSpace A g ↔ v (pairLast n)=v (pairIn x) ∧ v (pairPenult n)=v (pairIn z) := by
  constructor
  · intro hv
    have hx : terminalPairContrast (K:=K) (pairLast n) x ∈ annih (treeSpace A g) := by
      rw [shape]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    have hz : terminalPairContrast (K:=K) (pairPenult n) z ∈ annih (treeSpace A g) := by
      rw [shape]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have e := mem_annih.mp hx v hv
    have f := mem_annih.mp hz v hv
    rw [pair_contrast_read] at e f
    exact ⟨sub_eq_zero.mp e,sub_eq_zero.mp f⟩
  · rintro ⟨hx,hz⟩
    rw [←annih_annih (treeSpace A g)]
    apply mem_annih.mpr
    intro u hu
    rw [shape] at hu
    obtain ⟨r,hr,t,ht,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hr
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp ht
    have z0 : row (terminalPairContrast (pairLast n) x) v=0 := by
      rw [pair_contrast_read,hx,sub_self]
    have z1 : row (terminalPairContrast (pairPenult n) z) v=0 := by
      rw [pair_contrast_read,hz,sub_self]
    rw [row_apply,dotProduct_comm,←row_apply]
    change _ ⬝ᵥ v=0
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct]
    change a • row (terminalPairContrast (pairLast n) x) v +
      d • row (terminalPairContrast (pairPenult n) z) v=0
    rw [z0,z1,smul_zero,smul_zero,add_zero]

/-- Copying paid values preserves any retained eigenvector of a diagonal
which is genuinely constant on the physical pairs. -/
theorem terminalPairCopy_clock_eigen (x z : Fin n) (c : Fin (n+2) → K)
    (hx : c (pairLast n)=c (pairIn x))
    (hz : c (pairPenult n)=c (pairIn z))
    (v : Fin n → K) (a : K)
    (eig : diag (prefixRestrict (pairPrefixBound n) c) v=a • v) :
    diag c (terminalPairCopy x z v)=a • terminalPairCopy x z v := by
  have e (i : Fin n) : c (pairIn i)*v i=a*v i := congrFun eig i
  funext i
  change c i * terminalPairCopy x z v i = a * terminalPairCopy x z v i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa only [terminalPairCopy_last,hx] using e x
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [terminalPairCopy_penult,hz] using e z
    · change c (pairIn j)*terminalPairCopy x z v (pairIn j)=
        a*terminalPairCopy x z v (pairIn j)
      simpa only [terminalPairCopy_left] using e j

#print axioms terminalPairShape_iff
#print axioms terminalPairCopy_clock_eigen

end
end RKResearch.Certified.Graded.Reverse
