module

public import SquarePolynomialCode
public import CardSemantic
public import CardLaws

@[expose] public section

namespace ERKPhysical.FinalQuadratic
open Cards Polynomial Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem omRep {x y n m} (h : Represents x y) (j : Nat) (r : RList n m) :
    Represents (om arRef x j n) (om arReal y j m) := by
  induction r generalizing x y j with
  | nil => exact h
  | cons hg _ ih => exact ih (add_rep h (mul_rep hg (literal_rep 1 _))) (j+1)

theorem sq6Rep {a0 a1 a2 a3 a4 a5 : Ref} {b0 b1 b2 b3 b4 b5 : ℝ}
    (h0 : Represents a0 b0) (h1 : Represents a1 b1) (h2 : Represents a2 b2)
    (h3 : Represents a3 b3) (h4 : Represents a4 b4) (h5 : Represents a5 b5) :
    RList (sq6 arRef a0 a1 a2 a3 a4 a5) (sq6 arReal b0 b1 b2 b3 b4 b5) :=
  (.cons (mul_rep h0 h0)
  (.cons (add_rep (mul_rep h0 h1) (mul_rep h1 h0))
  (.cons (add_rep (add_rep (mul_rep h0 h2) (mul_rep h1 h1)) (mul_rep h2 h0))
  (.cons (add_rep (add_rep (add_rep (mul_rep h0 h3) (mul_rep h1 h2)) (mul_rep h2 h1)) (mul_rep h3 h0))
  (.cons (add_rep (add_rep (add_rep (add_rep (mul_rep h0 h4) (mul_rep h1 h3)) (mul_rep h2 h2)) (mul_rep h3 h1)) (mul_rep h4 h0))
  (.cons (add_rep (add_rep (add_rep (add_rep (add_rep (mul_rep h0 h5) (mul_rep h1 h4)) (mul_rep h2 h3)) (mul_rep h3 h2)) (mul_rep h4 h1)) (mul_rep h5 h0))
  (.cons (add_rep (add_rep (add_rep (add_rep (mul_rep h1 h5) (mul_rep h2 h4)) (mul_rep h3 h3)) (mul_rep h4 h2)) (mul_rep h5 h1))
  (.cons (add_rep (add_rep (add_rep (mul_rep h2 h5) (mul_rep h3 h4)) (mul_rep h4 h3)) (mul_rep h5 h2))
  (.cons (add_rep (add_rep (mul_rep h3 h5) (mul_rep h4 h4)) (mul_rep h5 h3))
  (.cons (add_rep (mul_rep h4 h5) (mul_rep h5 h4))
  (.cons (mul_rep h5 h5)
  .nil)))))))))))

theorem leftShiftRep {a x c d} (h : Represents a x) (r : RList c d) :
    Represents (leftShift arRef a c) (leftShift arReal x d) :=
  add_rep (omRep (literal_rep 0 1) 0 (.cons (literal_rep 0 1) r))
    (neg_rep (mul_rep h (omRep (literal_rep 0 1) 0 r)))

/-- The ordinary polynomial moment with exactly the requested coefficient cap. -/
noncomputable def nu (n : Nat) : ℝ[X] →ₗ[ℝ] ℝ :=
  ∑ k∈range n,(arReal.lit 1 (k+1)) • Polynomial.lcoeff ℝ k

theorem nu_apply (n : Nat) (P : ℝ[X]) :
    nu n P=∑ i∈range n,P.coeff i*arReal.lit 1 (i+1) := by
  simp [nu,LinearMap.sum_apply,LinearMap.smul_apply,mul_comm]

theorem om_sum (cs : List ℝ) (s : ℝ) (j : Nat) :
    om arReal s j cs=s+∑ i∈range cs.length,(pol cs).coeff i*arReal.lit 1 (j+i+1) := by
  induction cs generalizing s j with
  | nil => simp [om]
  | cons a cs ih =>
    rw [om,ih,List.length_cons,Finset.sum_range_succ']
    simp only [pol,coeff_add,coeff_X_mul_zero,coeff_X_mul,coeff_C_zero,coeff_C_succ,
      zero_add,add_zero,Nat.add_zero,arReal]
    simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    ring

theorem om_literal (cs : List ℝ) : om0 arReal cs=nu cs.length (pol cs) := by
  rw [om0,om_sum,nu_apply];simp [arReal]

theorem pol_sq6 (a0 a1 a2 a3 a4 a5 : ℝ) :
    pol (sq6 arReal a0 a1 a2 a3 a4 a5)= (pol [a0,a1,a2,a3,a4,a5])^2 := by
  simp [sq6,pol,arReal,map_add,map_mul]
  ring

noncomputable def Gpoly := pol (gIds.map v)
noncomputable def Pu := pol (poly arReal (puNodes.map v))
noncomputable def Pe := pol (poly arReal (peNodes.map v))

theorem gu_literal : v 1113=Gpoly.eval (v 3) :=
  ((evRep (immediate 3) (dataRep gIds)) 1113 gu_check).trans (ev_is_eval _ _)

theorem ge_literal : v 1121=Gpoly.eval 1 := by
  have h : v 10=1 := by exact_mod_cast literal_V (i:=10) 1 (by decide +kernel) (by decide +kernel)
  have he : v 1121=Gpoly.eval (v 10) :=
    ((evRep (immediate 10) (dataRep gIds)) 1121 ge_check).trans (ev_is_eval _ _)
  exact he.trans (congrArg Gpoly.eval h)

theorem g0_literal : v 137=nu 6 Gpoly := by
  have h : v 137=om0 arReal (gIds.map v) :=
    (omRep (literal_rep 0 1) 0 (dataRep gIds)) 137 g0_check
  exact h.trans (om_literal _)

theorem g1_literal : v 151=mu 6 Gpoly := by
  have h : v 151=bm arReal (arReal.lit 0 1) 0 (gIds.map v) :=
    (bmRep (literal_rep 0 1) 0 (dataRep gIds)) 151 g1_check
  exact h.trans (bm_mu _)

theorem square_literal : v 1103=nu 11 (Gpoly^2) := by
  have h : v 1103=om0 arReal (sq6 arReal (v 106) (v 107) (v 108) (v 109) (v 110) (v 111)) :=
    (omRep (literal_rep 0 1) 0
      (sq6Rep (immediate 106) (immediate 107) (immediate 108)
        (immediate 109) (immediate 110) (immediate 111))) 1103 sq_check
  rw [h,om_literal]
  change nu 11 (pol (sq6 arReal (v 106) (v 107) (v 108) (v 109) (v 110) (v 111)))=_
  rw [pol_sq6]
  rfl

theorem ku_literal : v 1209=Pu.eval (v 3) :=
  ((evRep (immediate 3) (polyRep (dataRep puNodes))) 1209 ku_check).trans (ev_is_eval _ _)

theorem ke_literal : v 1217=Pe.eval 1 := by
  have h : v 10=1 := by exact_mod_cast literal_V (i:=10) 1 (by decide +kernel) (by decide +kernel)
  have he : v 1217=Pe.eval (v 10) :=
    ((evRep (immediate 10) (polyRep (dataRep peNodes))) 1217 ke_check).trans (ev_is_eval _ _)
  exact he.trans (congrArg Pe.eval h)

private theorem leftShift_literal (y : ℝ) (cs : List ℝ) :
    leftShift arReal y cs=nu (cs.length+1) (X*pol cs)-y*nu cs.length (pol cs) := by
  rw [leftShift,om_literal,om_literal,List.length_cons,pol]
  simp [arReal,sub_eq_add_neg]

theorem iu_literal : v 1252=nu 11 (X*Pu)-v 7*nu 10 Pu := by
  have h : v 1252=leftShift arReal (v 7) (poly arReal (puNodes.map v)) :=
    (leftShiftRep (immediate 7) (polyRep (dataRep puNodes))) 1252 iu_check
  rw [h,leftShift_literal,poly_length,List.length_map]
  rfl

theorem ie_literal : v 1287=nu 11 (X*Pe)-v 7*nu 10 Pe := by
  have h : v 1287=leftShift arReal (v 7) (poly arReal (peNodes.map v)) :=
    (leftShiftRep (immediate 7) (polyRep (dataRep peNodes))) 1287 ie_check
  rw [h,leftShift_literal,poly_length,List.length_map]
  rfl

#print axioms g0_literal
#print axioms g1_literal
#print axioms square_literal
#print axioms gu_literal
#print axioms ge_literal
#print axioms ku_literal
#print axioms ke_literal
#print axioms iu_literal
#print axioms ie_literal

end ERKPhysical.FinalQuadratic

