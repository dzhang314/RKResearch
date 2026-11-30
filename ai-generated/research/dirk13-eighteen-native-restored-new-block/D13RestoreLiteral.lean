module

public import D13WeightedReads
public import D13Outputs
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Tail

open RKResearch Polynomial D13RationalRoot
open RKResearch.Certified.Graded.DIRK13Density
open RKResearch.Certified.Graded.DIRK13Hermite DIRK13Hermite.LiteralFold
open scoped Polynomial Matrix BigOperators
open DualMoment11.Jacobi (primitive)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def locB (r : Fin 4→ℝ) (i : Fin 8) : ℝ :=
  if i=5 then oldCopyA r else if i=7 then oldCopyB r else 0

private theorem loc0 (r : Fin 4→ℝ) : locB r 0=0 := by simp [locB]
private theorem loc5 (r : Fin 4→ℝ) : locB r 5=oldCopyA r := by simp [locB]
private theorem loc7 (r : Fin 4→ℝ) : locB r 7=oldCopyB r := by simp [locB]

private def dummy (x : V8) (r : Fin 4→ℝ) :=
  Matrix.diagonal (fullClocks x r (locB r))

private theorem dummy_nodes (x : V8) (r : Fin 4→ℝ) : nodes (dummy x r)=fullClocks x r (locB r) := by
  funext i
  simp [dummy,Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

theorem reflect_eq (x : V8) (r : Fin 4→ℝ) : 1-newC x r=newX x r := by
  funext i
  simp [newC]

private theorem bridgeW (x : V8) (r : Fin 4→ℝ) (j : Nat) :
    new (moment (dummy x r) (fullOutput x r) j)=physW x r j := by
  funext i
  simp only [dummy_nodes,moment,new_apply,physW,fullOutput,fullClocks,Sum.elim_inr,
    Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.one_apply,newC,sub_sub_cancel]

private theorem reduce_to_new (x : V8) (r : Fin 4→ℝ) (j : Nat) (f : ℝ[X])
    (f0 : f.eval 0=0) (fa : f.eval (oldCopyA r)=0) (fb : f.eval (oldCopyB r)=0) :
    row (moment (dummy x r) (fullOutput x r) j) (ev (nodes (dummy x r)) f)=
      row (physW x r j) (ev (newC x r) f) := by
  rw [row_apply,dotProduct,Fintype.sum_sum_type]
  have h0 : (∑ i : Fin 8,moment (dummy x r) (fullOutput x r) j (.inl i) *
      ev (nodes (dummy x r)) f (.inl i))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases H : copies 0 5 7 i
    · have e : f.eval (locB r i)=0 := by
        rcases H with eq|eq|eq <;> subst i
        · rw [loc0,f0]
        · rw [loc5,fa]
        · rw [loc7,fb]
      simp only [ev_fun,dummy_nodes,fullClocks,Sum.elim_inl,e,mul_zero]
    · simp only [moment,fullOutput,Sum.elim_inl,Pi.mul_apply,old_weight_support x r i H,zero_mul]
  rw [h0,zero_add,row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  have b := congrFun (bridgeW x r j) i
  simp only [new_apply] at b
  rw [b]
  simp [dummy_nodes,fullClocks]

private theorem scalar_pair (x : V8) (r : Fin 4→ℝ)
    (quad : HasQuadratureOrder 13 (fullOutput x r) (nodes (dummy x r)))
    (j : Nat) (hj : j≤5) :
    row (physW x r j) (ev (newC x r) (restorePoly r)) =
      ((j+1:ℕ):ℝ)⁻¹*row (physW x r (j+1)) (ev (newC x r) (restoreSource r)) := by
  have P := scalarPrimitiveIBP (dummy x r) (fullOutput x r) quad j hj (restoreSource r)
    (restoreSource_degree r)
  rw [restorePrim_eq,
    reduce_to_new x r j (restorePoly r) (restore_at_zero r).1 (restore_at_a r).1 (restore_at_b r).1,
    reduce_to_new x r (j+1) (restoreSource r) (restore_at_zero r).2 (restore_at_a r).2 (restore_at_b r).2] at P
  exact P

def actualRestore (x : V8) (r : Fin 4→ℝ) (T : M10) : M10 :=
  restore (uncorrected x r T) (ev (newC x r) (restoreSource r))
    (ev (newC x r) (restorePoly r)) (Fin.last 9)

structure LiteralRestoration (x : V8) (r : Fin 4→ℝ) (N : M10) : Prop where
  zeroUpperReversed : ∀ i j, j < i → N i j=0
  restoreValue : mat N (ev (newC x r) (restoreSource r))=ev (newC x r) (restorePoly r)
  laws : ProbeLaws N (physG x r) (physH x r) (newX x r)
  scalarReads : ReadLaws (physG x r) (physH x r) (newX x r) (physDef x r N)

/-- Actual ten physical reverse rows after the rank-one restoration.
All nine transpose reads survive the correction. This theorem uses
only the selected scalar data and their exact degree-twelve quadrature;
the eight-stage old decoder is separate. -/
theorem actual_restored_reads (x : V8) (S : SelectedRoot x) {r : Fin 4→ℝ}
    (R : DensityRoots x r)
    (pure : ∀ p : ℝ[X],p.natDegree≤12 →
      quad (cardWeight (actualNodes x r)) (actualNodes x r) p=integral01 p)
    (bad : 14*quad (cardWeight (actualNodes x r)) (actualNodes x r) ((1-X)^13)<1) :
    ∃ N : M10, LiteralRestoration x r N := by
  have Rt := density_roots_tight x S.inBox R
  obtain ⟨T,H⟩ := actual_reverse_reads x S Rt
  let N0 := uncorrected x r T
  let N := actualRestore x r T
  let F := ev (newC x r) (restorePoly r)
  let U := ev (newC x r) (restoreSource r)
  let g := physG x r
  let h := physH x r
  let y := newX x r
  have pay : CopyPay (newC x r) g h y 0 (oldCopyA r) (oldCopyB r) := by
    simpa only [g,h,y,physG,physH,reflect_eq x r] using literal_copy_pay x S R
  have quad : HasQuadratureOrder 13 (fullOutput x r) (nodes (dummy x r)) := by
    rw [dummy_nodes]
    exact (output_both x r (locB r) (loc0 r) (loc5 r) (loc7 r) pure bad).1
  have killF (p : V10) (p6 : p∈P6 g h y) : row p F=0 :=
    pay.kill (by decide : 6≤6) (restorePoly_degree r) (restore_at_zero r).1
      (restore_at_a r).1 (restore_at_b r).1 p6
  have killU (p : V10) (p6 : p∈P6 g h y) : row p U=0 :=
    pay.kill (by decide : 6≤6) ((restoreSource_degree r).trans (by decide)) (restore_at_zero r).2
      (restore_at_a r).2 (restore_at_b r).2 p6
  let L := uncorrected_laws x S.inBox Rt H
  let D := uncorrected_scalar x S.inBox Rt H
  have keep (p : V10) (p6 : p∈P6 g h y) (ap6 : mat N0.transpose p∈P6 g h y) :
      mat N.transpose p=mat N0.transpose p := by
    apply restore_transpose_read
    rw [killF p p6,transPair,killU _ ap6]
  have G6 : g∈P6 g h y := Submodule.subset_span (by simp)
  have H6 : h∈P6 g h y := Submodule.subset_span (by simp)
  have YH6 : y*h∈P6 g h y := Submodule.subset_span (by simp)
  have kg : mat N.transpose g=mat N0.transpose g :=
    keep g G6 (probes_mono _ _ _ (show 6≤6 by decide) (show 6≤8 by decide) L.aG)
  have kh : mat N.transpose h=mat N0.transpose h := by
    obtain ⟨a,b,e⟩ := L.affineH
    apply keep h H6
    rw [e]
    exact (P6 g h y).add_mem ((P6 g h y).smul_mem _ H6) ((P6 g h y).smul_mem _ YH6)
  have kyh : mat N.transpose (y*h)=mat N0.transpose (y*h) :=
    keep _ YH6 L.aYH
  have preserveW (j : Nat) (hj : j≤5) : mat N.transpose (physW x r j)=
      mat N0.transpose (physW x r j) := by
    apply restore_transpose_read
    have k := killU (physDef x r N0 j) (D.paid 6 j (by decide) (by omega))
    simp only [physDef,row_apply,sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero] at k
    rw [transPair,scalar_pair x r quad j hj]
    exact k.symm
  have keepD (j : Nat) (hj : j≤5) : physDef x r N j=physDef x r N0 j := by
    unfold physDef
    rw [preserveW j hj]
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · intro i j hj
    exact restored_reverse_zero _ _ _ (weighted_reverse_zero _ _ T H.triangular) i j hj
  · exact restore_value N0 U F _ (restore_literal_nonzero x S.inBox R)
  · refine ⟨L.localG,?_,?_,?_⟩
    · rw [kg]; exact L.aG
    · obtain ⟨a,b,e⟩ := L.affineH
      exact ⟨a,b,kh.trans e⟩
    · rw [kyh]; exact L.aYH
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [keepD 0 (by decide)]; exact D.d0
    · rw [keepD 1 (by decide)]; exact D.d1
    · rw [keepD 2 (by decide)]; exact D.d2
    · rw [keepD 3 (by decide)]; exact D.d3
    · rw [keepD 4 (by decide)]; exact D.d4
    · rw [keepD 5 (by decide)]; exact D.d5

/-- Unconditional real existence of the restored ten-row new block and
its signed physical read laws, before the separate old decoder. -/
theorem exists_actual_restored_reads : ∃ (x : V8) (r : Fin 4→ℝ) (N : M10),
    SelectedRoot x ∧ DensityRoots x r ∧ LiteralRestoration x r N := by
  obtain ⟨x,r,S,R,_,P,B⟩ := exists_actual_scalar_rule
  obtain ⟨N,L⟩ := actual_restored_reads x S R P B
  exact ⟨x,r,N,S,R,L⟩

#print axioms actual_restored_reads
#print axioms exists_actual_restored_reads

end
end RKResearch.Certified.Graded.DIRK13Tail
