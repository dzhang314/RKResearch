module
public import ERK12WidthEighteenLobattoMaskTransfer

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Polynomial RKCert.Endpoint LobattoIntervals CardinalPair
noncomputable section

/-- The reflected omitted-clock law for every actual real
selection of at most three marks among 1 and the five interior
Lobatto roots, excluding the true receiver. -/
theorem real_lobatto_reflected_omitted_primitive
    (T : Finset ℝ) (x : ℝ) (few : T.card≤3)
    (roots : ∀ a∈T,a=1∨originalLobattoClockD a=0)
    (target : x=1∨originalLobattoClockD x=0) (omitted : x∉T) :
    (primitive (X*nodalHull T)).eval x≠0 := by
  obtain ⟨z,grid⟩ := exists_indexed_real_lobatto_grid
  obtain ⟨j,jm,read⟩ := grid.reverseLabel x target
  obtain ⟨xs,mask,len,valid,product⟩ := exact_lobatto_factor_mask grid reverseIds (by decide)
    (fun i im=>(reverseIds_mem.mp im).2) j T (fun hit=>omitted (read ▸ hit))
    (fun a ha=>grid.reverseLabel a (roots a ha))
  have size : xs.length≤3 := len ▸ few
  have nz := real_lobatto_nonzero_of_mask grid (reverseIds_mem.mp jm).2 valid
    (size.trans (by decide)) (reverse_lobatto_mask_nonzero jm mask size)
  rwa [product,read] at nz

/-- The forward primitive law for exactly four distinct factors
among 0 and the five interior roots, evaluated at any actual
omitted interior root or the unit clock. -/
theorem real_lobatto_forward_omitted_primitive
    (T : Finset ℝ) (x : ℝ) (four : T.card=4)
    (roots : ∀ a∈T,a=0∨originalLobattoClockD a=0)
    (target : x=1∨originalLobattoClockD x=0) (omitted : x∉T) :
    (primitive (X*nodalHull T)).eval x≠0 := by
  obtain ⟨z,grid⟩ := exists_indexed_real_lobatto_grid
  obtain ⟨j,jm,read⟩ := grid.reverseLabel x target
  obtain ⟨xs,mask,len,valid,product⟩ := exact_lobatto_factor_mask grid forwardIds (by decide)
    (fun i im=>(forwardIds_mem.mp im).trans (by decide)) j T (fun hit=>omitted (read ▸ hit))
    (fun a ha=>grid.forwardLabel a (roots a ha))
  have size : xs.length=4 := len.trans four
  have nz := real_lobatto_nonzero_of_mask grid (reverseIds_mem.mp jm).2 valid
    (size.le) (forward_lobatto_mask_nonzero jm mask size)
  rwa [product,read] at nz

#print axioms real_lobatto_reflected_omitted_primitive
#print axioms real_lobatto_forward_omitted_primitive

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
