module

public import ERKLiteralOneTerminalCopy

@[expose] public section

/-! # One literal profile duplicate has an exact next-order unary discrepancy -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n p : ℕ}
variable {A : Matrix (Fin (n+1)) (Fin (n+1)) K} {b : Fin (n+1)→K}

/-- If the original final stage copies true profiles through size p,
dropping precisely that stage retains ordinary order p and leaves
only a single literal unary discrepancy at size p+1. Its row kills
all true weight vectors through size p−1 in the retained prefix. -/
theorem literalTerminalFold_exact_unary_gap
    (st : ∀ i j,i≤j → A i j=0) (enough : 2≤p) (ho : HasOrder (p+1) A b)
    (x : Fin n) (echo : ∀ v∈treeSpace A (p-1), v (Fin.last n)=v x.castSucc) :
    let B := prefixMatrix A (Nat.le_succ n)
    let w := literalTerminalFold x b
    let η := literalTerminalDiscrepancy A x
    HasOrder p B w ∧ HasOnlyUnaryDefect (p+1) B w η (b (Fin.last n)) ∧
      η∈annih (treeSpace B (p-2)) := by
  let B := prefixMatrix A (Nat.le_succ n)
  let w := literalTerminalFold x b
  let η := literalTerminalDiscrepancy A x
  let S := literalTerminalCopy (K:=K) x
  have echoTree (u : FiniteRootedTree) (paid : (u.order : ℕ)≤p) :
      Φ u A (Fin.last n)=Φ u A x.castSucc :=
    echo _ (Φ_mem_treeSpace A u (by omega))
  have copied (u : FiniteRootedTree) (paid : (u.order : ℕ)≤p) : S (Φ u B)=Φ u A := by
    rw [show Φ u B=prefixRestrict (Nat.le_succ n) (Φ u A) from Φ_prefix st _ u]
    exact literalTerminalCopy_restrict x _ (echoTree u paid)
  have adv (u : FiniteRootedTree) (paid : (u.order : ℕ)≤p-1) :
      mat A (S (Φ u B))=S (mat B (Φ u B)) := by
    rw [copied u (by omega)]
    have h := copied (.leaf ◂ u) (by simp only [FiniteRootedTree.order,PNat.add_coe,PNat.one_coe]; omega)
    simpa only [Φ,one_mul,mat_apply] using h.symm
  have ord : HasOrder p B w := literalTerminalFold_hasOrder st (fun t ht=>ho t (by omega)) x echoTree
  have paid : η∈annih (treeSpace B (p-2)) := by
    apply mem_annih.mpr
    have inc : treeSpace B (p-2)≤LinearMap.ker (row η) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,ht,rfl⟩
      have h := literalTerminalCopy_advance st x (Φ t B)
      change mat A (S (Φ t B))=S (mat B (Φ t B))+row η (Φ t B) • coordinate (K:=K) (Fin.last n) at h
      rw [adv t (by omega)] at h
      have e := congrFun h (Fin.last n)
      have self : coordinate (K:=K) (Fin.last n) (Fin.last n)=1 := by classical simp [coordinate]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,self,mul_one] at e
      exact LinearMap.mem_ker.mpr (by linear_combination -e)
    exact fun u hu=>LinearMap.mem_ker.mp (inc hu)
  refine ⟨ord,?_,paid⟩
  intro u top
  have original := ho u top.le
  change (u.factorial : K)*row b (Φ u A)=1 at original
  change (u.factorial : K)*(row w (Φ u B)+b (Fin.last n)*unaryDefectRead B η u)=1
  have eq : row b (Φ u A)=row w (Φ u B)+b (Fin.last n)*unaryDefectRead B η u := by
    cases u with
    | leaf =>
      change 1=p+1 at top
      omega
    | butcherProduct left right =>
      have sizes : (left.order : ℕ)+(right.order : ℕ)=p+1 := by
        simpa only [FiniteRootedTree.order,PNat.add_coe] using top
      have lp := left.order.pos
      have rp := right.order.pos
      have rightPaid : (right.order : ℕ)≤p := by omega
      cases left with
      | leaf =>
        simp only [Φ,one_mul,unaryDefectRead]
        change row b (mat A (Φ right A))=row w (mat B (Φ right B))+b (Fin.last n)*row η (Φ right B)
        have e := literalTerminalCopy_advance_read st x (Φ right B) b
        change row b (mat A (S (Φ right B)))-row w (mat B (Φ right B))=b (Fin.last n)*row η (Φ right B) at e
        rw [copied right rightPaid] at e
        linear_combination e
      | butcherProduct l d =>
        have s : (l.order : ℕ)+(d.order : ℕ)+(right.order : ℕ)=p+1 := by
          simpa only [FiniteRootedTree.order,PNat.add_coe] using sizes
        have a := l.order.pos
        have z := d.order.pos
        have leftPaid : ((FiniteRootedTree.butcherProduct l d).order : ℕ)≤p := by
          simpa only [FiniteRootedTree.order,PNat.add_coe] using (show (l.order : ℕ)+(d.order : ℕ)≤p by omega)
        change row b (Φ (l ◂ d) A*mat A (Φ right A))=
          row w (Φ (l ◂ d) B*mat B (Φ right B))+b (Fin.last n)*0
        have q : mat A (Φ right A)=S (mat B (Φ right B)) := by
          rw [←copied right rightPaid]
          exact adv right (by omega)
        rw [←copied _ leftPaid,q,←literalTerminalCopy_mul,←literalTerminalFold_read,mul_zero,add_zero]
  rw [←eq]
  exact original

#print axioms literalTerminalFold_exact_unary_gap

end
end RKResearch.Certified.Graded.Reverse
