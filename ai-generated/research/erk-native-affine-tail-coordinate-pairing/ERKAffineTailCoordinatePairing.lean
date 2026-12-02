module

public import ERKAffineTailProduct

@[expose] public section

/-! # Coordinate values of the signed bilinear form of an affine tail -/
namespace RKResearch.Certified.Graded.Reverse
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

private theorem coordinate_product_read (w u : Fin n→K) (j : Fin n) :
    row w (coordinate j*u)=w j*u j := by
  rw [mul_comm (coordinate j) u]
  change row w (diag u (coordinate j))=_
  rw [←row_diag,row_coordinate,diag_apply,mul_comm]

private theorem coordinate_same (j : Fin n) : coordinate (K:=K) j j=1 := by
  classical
  simp [coordinate]

private theorem coordinate_other {i j : Fin n} (h : j≠i) : coordinate (K:=K) i j=0 := by
  classical
  simp [coordinate,h]

/-- One physically selected donor entry of the original signed
pairing. At a donor outside the anchors, the exact quadratic
correction vanishes; at the two anchors it has opposite signs. -/
theorem affine_tail_coordinate_bilinear_read
    (a d : Fin n) (θ : K) (choice : Fin n⊕K) (b : Fin (n+2)→K)
    (u : Fin n→K) (j : Fin n) :
    let P := affineReadbackRow a d θ
    let T := affineTailTerminalReadback a d choice
    let w := linearTailFold P T b
    row b (linearTailCopy P T (coordinate j)*linearTailCopy P T u)=
      w j*u j + affineTailQuadraticCoefficient θ choice b*
        (coordinate (K:=K) j d-coordinate j a)*(u d-u a) := by
  have e := affine_tail_weighted_product_defect a d θ choice b (coordinate j) u
  dsimp only at e ⊢
  rw [coordinate_product_read] at e
  linear_combination e

/-- At the later affine anchor the coefficient of the phase difference
is exactly the original second moment; it is not the folded weight. -/
theorem affine_tail_second_anchor_bilinear_read
    {a d : Fin n} (ad : a≠d) (θ : K) (choice : Fin n⊕K) (b : Fin (n+2)→K)
    (u : Fin n→K) :
    let P := affineReadbackRow a d θ
    let T := affineTailTerminalReadback a d choice
    let w := linearTailFold P T b
    row b (linearTailCopy P T (coordinate d)*linearTailCopy P T u)=
      w d*u a+(w d+affineTailQuadraticCoefficient θ choice b)*(u d-u a) := by
  have e := affine_tail_coordinate_bilinear_read a d θ choice b u d
  dsimp only at e ⊢
  rw [coordinate_same,coordinate_other ad,sub_zero,mul_one] at e
  linear_combination e

/-- At the earlier affine anchor the excess over its folded mass
is minus the same quadratic coefficient times the phase difference. -/
theorem affine_tail_first_anchor_bilinear_read
    {a d : Fin n} (ad : a≠d) (θ : K) (choice : Fin n⊕K) (b : Fin (n+2)→K)
    (u : Fin n→K) :
    let P := affineReadbackRow a d θ
    let T := affineTailTerminalReadback a d choice
    let w := linearTailFold P T b
    row b (linearTailCopy P T (coordinate a)*linearTailCopy P T u)=
      w a*u a-affineTailQuadraticCoefficient θ choice b*(u d-u a) := by
  have e := affine_tail_coordinate_bilinear_read a d θ choice b u a
  dsimp only at e ⊢
  rw [coordinate_other ad.symm,coordinate_same] at e
  linear_combination e

/-- Outside the two affine anchors the true pairing is simply the
retained folded mass times the same physical read. This includes
a literal third-site copy in the terminal readback. -/
theorem affine_tail_other_bilinear_read
    {a d j : Fin n} (ja : j≠a) (jd : j≠d) (θ : K)
    (choice : Fin n⊕K) (b : Fin (n+2)→K) (u : Fin n→K) :
    let P := affineReadbackRow a d θ
    let T := affineTailTerminalReadback a d choice
    let w := linearTailFold P T b
    row b (linearTailCopy P T (coordinate j)*linearTailCopy P T u)=w j*u j := by
  have e := affine_tail_coordinate_bilinear_read a d θ choice b u j
  dsimp only at e ⊢
  rw [coordinate_other jd.symm,coordinate_other ja.symm,sub_self,mul_zero,zero_mul,add_zero] at e
  exact e

#print axioms affine_tail_coordinate_bilinear_read
#print axioms affine_tail_first_anchor_bilinear_read
#print axioms affine_tail_second_anchor_bilinear_read
#print axioms affine_tail_other_bilinear_read

end
end RKResearch.Certified.Graded.Reverse
