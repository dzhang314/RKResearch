module

public import ERKLastTwoPairImage

@[expose] public section

/-! # The exact copied lower numerical room is the advanced contrast kernel -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n g : ℕ}
variable {A : Matrix (Fin (n+2)) (Fin (n+2)) K}

private theorem pairIn_ne_pen (i : Fin n) : pairIn i≠pairPenult n := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val=n at h
  exact (Nat.ne_of_lt i.isLt) h

private theorem pairIn_ne_last (i : Fin n) : pairIn i≠pairLast n := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val=n+1 at h
  have r := i.isLt
  omega

private theorem pairPen_ne_last (n : ℕ) : pairPenult n≠pairLast n := by
  intro eq
  have h := congrArg Fin.val eq
  change n=n+1 at h
  omega

/-- The true original lower-grade space falls by exactly one dimension
inside the copied room. If the advanced contrast is nonzero, it gives
exactly that additional equation, not just one available paid read. -/
theorem terminalPairAdvance_exact_previous_kernel
    (strict : ∀ i j, i ≤ j → A i j=0) (x z : Fin n)
    (shape : annih (treeSpace A (g+1)) =
      K ∙ terminalPairContrast (pairLast n) x ⊔ K ∙ terminalPairContrast (pairPenult n) z)
    (r2 : finrank K (annih (treeSpace A (g+1)))=2)
    (r3 : finrank K (annih (treeSpace A g))=3)
    (nz : terminalPairAdvance A x z (pairPenult n) z≠0) :
    let η := terminalPairAdvance A x z (pairPenult n) z
    (∀ v, row η v=0 ↔ terminalPairCopy x z v∈treeSpace A g) ∧
      η∈annih (treeSpace (pairPrefix A) g) := by
  classical
  let η := terminalPairAdvance A x z (pairPenult n) z
  let r : Fin (n+2) → K := A (pairPenult n)-A (pairIn z)
  let W := annih (treeSpace A (g+1))
  let L := annih (treeSpace A g)
  let P := W ⊔ K∙r
  have earlier (i : Fin n) : pairIn i ≤ pairPenult n := by
    change i.val ≤ n
    exact i.isLt.le
  have pen0 : r (pairPenult n)=0 := by
    simp only [r,Pi.sub_apply,strict _ _ le_rfl,strict _ _ (earlier z),sub_self]
  have last0 : r (pairLast n)=0 := by
    simp only [r,Pi.sub_apply,strict _ _ (Fin.le_last _),sub_self]
  have fr : terminalPairFold x z r=η := by
    change terminalPairFold x z r=terminalPairAdvance A x z (pairPenult n) z
    simp only [terminalPairFold_apply,pen0,last0,zero_smul,add_zero,
      terminalPairAdvance_penult strict]
    rfl
  have originalPay : r∈L := by
    apply mem_annih.mpr
    intro v hv
    have a := mat_treeSpace A g hv
    have m := ((terminalPairShape_iff shape _).mp a).2
    change (A (pairPenult n)-A (pairIn z)) ⬝ᵥ v=0
    rw [sub_dotProduct]
    exact sub_eq_zero.mpr m
  have notW : r∉W := by
    intro h
    have e : r ∈ K ∙ terminalPairContrast (pairLast n) x ⊔
        K ∙ terminalPairContrast (pairPenult n) z := by
      change r ∈ annih (treeSpace A (g+1)) at h
      rwa [shape] at h
    obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp e
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have pen := congrFun eq (pairPenult n)
    have last := congrFun eq (pairLast n)
    have dz : d=0 := by
      simp [terminalPairContrast,coordinate, pairPen_ne_last n,
        (pairIn_ne_pen x).symm,(pairIn_ne_pen z).symm,pen0] at pen
      exact pen
    have az : a=0 := by
      simp [terminalPairContrast,coordinate, (pairPen_ne_last n).symm,
        (pairIn_ne_last x).symm,(pairIn_ne_last z).symm,last0] at last
      exact last
    have rz : r=0 := by
      rw [az,dz,zero_smul,zero_smul,add_zero] at eq
      exact eq.symm
    apply nz
    change η=0
    rw [←fr,rz,map_zero]
  have inc : P ≤ L := sup_le (annih_antitone (treeSpace_mono A (Nat.le_succ g)))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr originalPay)
  have grow : W < P := lt_of_le_of_ne le_sup_left (fun e =>
    notW (e.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self r) : r∈P)))
  have exactL : L=P := by
    symm
    apply Submodule.eq_of_le_of_finrank_le inc
    have h := Submodule.finrank_lt_finrank_of_lt grow
    change finrank K W<finrank K P at h
    change finrank K W=2 at r2
    change finrank K L=3 at r3
    omega
  have copies (v : Fin n → K) : terminalPairCopy x z v∈treeSpace A (g+1) := by
    exact (terminalPairShape_iff shape _).mpr ⟨by
      simp only [terminalPairCopy_last,terminalPairCopy_left],by
      simp only [terminalPairCopy_penult,terminalPairCopy_left]⟩
  have iffK (v : Fin n → K) : row η v=0 ↔ terminalPairCopy x z v∈treeSpace A g := by
    constructor
    · intro h
      rw [←annih_annih (treeSpace A g)]
      apply mem_annih.mpr
      intro u hu
      change u∈L at hu
      rw [exactL] at hu
      obtain ⟨a,ha,d,hd,rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hd
      have za : row a (terminalPairCopy x z v)=0 := mem_annih.mp ha _ (copies v)
      have zr : row r (terminalPairCopy x z v)=0 := by
        rw [←terminalPairFold_read,fr]
        exact h
      calc
        row (terminalPairCopy x z v) (a+k • r) =
            row (a+k • r) (terminalPairCopy x z v) := by
          rw [row_apply,row_apply,dotProduct_comm]
        _ = row a (terminalPairCopy x z v) + k * row r (terminalPairCopy x z v) := by
          simp only [row_apply,add_dotProduct,smul_dotProduct,smul_eq_mul]
        _ = 0 := by rw [za,zr,mul_zero,add_zero]
    · intro h
      rw [←fr,terminalPairFold_read]
      exact mem_annih.mp originalPay _ h
  refine ⟨iffK,?_⟩
  apply mem_annih.mpr
  have inc : treeSpace (pairPrefix A) g ≤ LinearMap.ker (row η) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    change row η (Φ t (pairPrefix A))=0
    rw [Φ_prefix strict]
    apply (iffK _).mpr
    have v : Φ t A∈treeSpace A g := Φ_mem_treeSpace A t ht
    obtain ⟨hx,hz⟩ := (terminalPairShape_iff shape _).mp
      (treeSpace_mono A (Nat.le_succ g) v)
    rw [terminalPairCopy_restrict _ _ _ hx hz]
    exact v
  exact fun _ hv => LinearMap.mem_ker.mp (inc hv)

#print axioms terminalPairAdvance_exact_previous_kernel

end
end RKResearch.Certified.Graded.Reverse
