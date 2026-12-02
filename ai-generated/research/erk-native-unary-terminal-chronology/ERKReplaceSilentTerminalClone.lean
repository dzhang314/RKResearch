module

public import ERKUnaryDefectRepair
public import RKCert.ReviewedNative.EndpointAdjoint

@[expose] public section

/-! # A silent literal last stage can be reused as a strict repaired clone -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n p : ℕ}
variable {A : Matrix (Fin (n+1)) (Fin (n+1)) K} {b η : Fin (n+1) → K} {κ : K}

/-- Copy the selected actual row into the literal last slot, leaving
every other row unchanged. There is no stage permutation. -/
def terminalCloneSource (j i : Fin (n+1)) : Fin (n+1) :=
  if i=Fin.last n then j else i

def terminalCloneMatrix (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (j : Fin (n+1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) K := fun i k => A (terminalCloneSource j i) k

def terminalCloneWeight (b : Fin (n+1) → K) (j : Fin (n+1)) : Fin (n+1) → K :=
  b-b j • coordinate j+b j • coordinate (Fin.last n)

theorem terminalClone_strict (strict : ∀ i k, i ≤ k → A i k=0) (j : Fin (n+1)) :
    ∀ i k,i ≤ k → terminalCloneMatrix A j i k=0 := by
  intro i k ik
  change A (terminalCloneSource j i) k=0
  by_cases iEnd : i=Fin.last n
  · subst i
    have kEnd := le_antisymm (Fin.le_last k) ik
    subst k
    simpa [terminalCloneSource] using strict j (Fin.last n) (Fin.le_last j)
  · simp [terminalCloneSource,iEnd]
    exact strict i k ik

private theorem clone_mulVec (strict : ∀ i k, i ≤ k → A i k=0)
    (j : Fin (n+1)) (v : Fin (n+1) → K) :
    terminalCloneMatrix A j *ᵥ (v ∘ terminalCloneSource j) =
      (A*ᵥv) ∘ terminalCloneSource j := by
  funext i
  change (∑ k,A (terminalCloneSource j i) k*v (terminalCloneSource j k))=
    ∑ k,A (terminalCloneSource j i) k*v k
  apply Finset.sum_congr rfl
  intro k _
  by_cases endk : k=Fin.last n
  · subst k
    rw [strict _ _ (Fin.le_last _),zero_mul,zero_mul]
  · simp [terminalCloneSource,endk]

/-- The replaced last numerical profile is an exact clone at every
rooted size. Every retained original numerical profile is unchanged. -/
theorem terminalClone_phi (strict : ∀ i k, i ≤ k → A i k=0)
    (j : Fin (n+1)) (t : FiniteRootedTree) :
    Φ t (terminalCloneMatrix A j) = Φ t A ∘ terminalCloneSource j := by
  induction t with
  | leaf => rfl
  | butcherProduct a d ia id =>
    rw [Φ,Φ,ia,id,clone_mulVec strict]
    rfl

private theorem clone_pair_unchanged (v q : Fin (n+1) → K) (j : Fin (n+1))
    (raw : q (Fin.last n)=0) :
    row q (v ∘ terminalCloneSource j)=row q v := by
  simp only [row_apply,dotProduct,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases iEnd : i=Fin.last n
  · subst i
    simp only [raw,zero_mul]
  · simp [terminalCloneSource,iEnd]

private theorem coordinate_pair_at (i : Fin (n+1)) (v : Fin (n+1) → K) :
    coordinate (K:=K) i ⬝ᵥ v=v i := by
  rw [dotProduct_comm,←row_apply,row_coordinate]

theorem terminalClone_output (b v : Fin (n+1) → K) (j : Fin (n+1))
    (raw : b (Fin.last n)=0) (pre : j≠Fin.last n) :
    row (terminalCloneWeight b j) (v ∘ terminalCloneSource j)=row b v := by
  let u := v ∘ terminalCloneSource j
  have h : row (terminalCloneWeight b j) u =
      row b u-b j*u j+b j*u (Fin.last n) := by
    simp only [terminalCloneWeight,row_apply,sub_dotProduct,add_dotProduct,
      smul_dotProduct,smul_eq_mul,coordinate_pair_at]
  change row (terminalCloneWeight b j) u=row b v
  rw [h,clone_pair_unchanged _ _ _ raw]
  have a : u j=v j := by simp [u,terminalCloneSource,pre]
  have d : u (Fin.last n)=v j := by simp [u,terminalCloneSource]
  rw [a,d,sub_add_cancel]

/-- At an actual silent literal terminal, replace it by a strict clone
of an earlier live row and move that row's output weight to the clone.
The same last slot now pays the missing unary order step. -/
theorem strict_silent_terminal_repairs_unary_defect
    (strict : ∀ i j, i ≤ j → A i j=0) (enough : 3≤p)
    (previous : HasOrder (p-1) A b) (gap : HasOnlyUnaryDefect p A b η κ)
    (raw : b (Fin.last n)=0) (terminalPay : η (Fin.last n)=0)
    (pay : η∈annih (treeSpace A (p-3))) :
    ∃ (U : Matrix (Fin (n+1)) (Fin (n+1)) K) (w : Fin (n+1) → K),
      (∀ i k,i ≤ k → U i k=0) ∧ HasOrder p U w := by
  obtain ⟨j,hj⟩ := exists_lastActive previous (by omega)
  have pre : j≠Fin.last n := fun e => hj.live (e.symm ▸ raw)
  let T := terminalCloneMatrix A j
  let w := terminalCloneWeight b j
  have editStrict : ∀ i k,i ≤ k → T i k=0 := terminalClone_strict strict j
  have prev : HasOrder (p-1) T w := by
    intro t ht
    change (t.factorial : K)*row (terminalCloneWeight b j) (Φ t (terminalCloneMatrix A j))=1
    rw [terminalClone_phi strict,terminalClone_output b _ j raw pre]
    exact previous t ht
  have moved : HasOnlyUnaryDefect p T w η κ := by
    intro t ht
    have e := gap t ht
    have d : unaryDefectRead T η t=unaryDefectRead A η t := by
      cases t with
      | leaf => rfl
      | butcherProduct a u =>
        cases a with
        | leaf =>
          simp only [unaryDefectRead,T,terminalClone_phi strict,
            clone_pair_unchanged _ _ _ terminalPay]
        | butcherProduct a d => rfl
    change (t.factorial : K)*(row (terminalCloneWeight b j)
      (Φ t (terminalCloneMatrix A j))+κ*unaryDefectRead T η t)=1
    rw [terminalClone_phi strict,terminalClone_output b _ j raw pre,d]
    exact e
  have tp : η∈annih (treeSpace T (p-3)) := by
    apply mem_annih.mpr
    have h : treeSpace T (p-3)≤LinearMap.ker (row η) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,ht,rfl⟩
      change row η (Φ t (terminalCloneMatrix A j))=0
      rw [terminalClone_phi strict,clone_pair_unchanged _ _ _ terminalPay]
      exact mem_annih.mp pay _ (Φ_mem_treeSpace _ _ ht)
    exact fun _ hv => LinearMap.mem_ker.mp (h hv)
  have lastLive : w (Fin.last n)≠0 := by
    classical
    simpa [w,terminalCloneWeight,raw,coordinate,pre.symm,Ne.symm pre] using hj.live
  have e (i : Fin (n+1)) (h : Fin.last n ≤ i) : η i=0 := by
    rw [le_antisymm (Fin.le_last i) h]
    exact terminalPay
  obtain ⟨U,us,ord,_⟩ :=
    strict_late_row_repairs_unary_defect editStrict enough prev moved _ lastLive e tp
  exact ⟨U,w,us,ord⟩

#print axioms terminalClone_phi
#print axioms strict_silent_terminal_repairs_unary_defect

end
end RKResearch.Certified.Graded.Reverse
