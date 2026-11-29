module

public import RKCert.ReviewedNative.DIRK11RadauPureRow
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Literal tied second/third/fourth physical rows. These identities use
only the two elementary Radau relations, without a D360 field expansion. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

variable {K : Type*} [Field K] [CharZero K]

def earlyRho (x y : K) : K := (2-3*x)*x/((2-3*y)*y)
def earlyYDirt (y : K) : K := -y^3/(6*(1-y))
def earlyYSelf (y : K) : K := y/2+y^2/(6*(1-y))
def earlyXY (x y : K) : K :=
  (x^2/2-(1-x)*x)/y+earlyRho x y*y^2/(6*(1-y))

def earlyEY (y : K) (j : ℕ) : K :=
  ((j+1:ℕ):K)*(earlyYDirt y+earlyYSelf y*y^j)-y^(j+1)
def earlyEX (x y : K) (j : ℕ) : K :=
  ((j+1:ℕ):K)*(earlyRho x y*earlyYDirt y+earlyXY x y*y^j+(1-x)*x^j)
    -x^(j+1)

theorem early_radau_denoms {x y : K} (ss : x+y=6/5) (pp : x*y=3/10) :
    y ≠ 0 ∧ 1-y ≠ 0 ∧ 2-3*y ≠ 0 := by
  constructor
  · intro h; rw [h,mul_zero] at pp; norm_num at pp
  constructor
  · intro h
    have e : y=1 := by linear_combination -h
    have d : x=1/5 := by linear_combination ss-e
    rw [e,d] at pp
    norm_num at pp
  · intro h
    have e : y=2/3 := by linear_combination -(1/3:K)*h
    have d : x=8/15 := by linear_combination ss-e
    rw [e,d] at pp
    norm_num at pp

/-- The interpolation ratio after cancellation of the two Radau
cardinal weights. Its denominator is a consequence of the two
Radau relations, not a condition on the chosen real branch. -/
theorem early_ratio_cardinal {x y : K} (ss : x+y=6/5) (pp : x*y=3/10) (ne : x≠y) :
    radauTap x y ≠ 0 ∧ earlyRho x y*radauTap x y = -radauTap y x := by
  obtain ⟨ny,_,dy⟩ := early_radau_denoms ss pp
  have nx : x≠0 := (early_radau_denoms
    (x:=y) (y:=x) (by rw [add_comm,ss]) (by rw [mul_comm,pp])).1
  have nxy := sub_ne_zero.mpr ne
  have nyx := sub_ne_zero.mpr ne.symm
  refine ⟨div_ne_zero (fun h => dy (by linear_combination 6*h)) (mul_ne_zero nx nxy),?_⟩
  unfold earlyRho radauTap
  field_simp [nx,ny,dy,nxy,nyx]
  ring

/-- Algebraic normalized E2/E3 cancellation and E4 ratio on the two
actual early ghost rows. The surplus residuals factor through the
Radau sum and product, rather than numerical evaluations. -/
theorem early_radau_primitives {x y : K} (ss : x+y=6/5) (pp : x*y=3/10) :
    (earlyEX x y 1=0 ∧ earlyEY y 1=0) ∧
    (earlyEX x y 2=0 ∧ earlyEY y 2=0) ∧
    earlyEX x y 3=earlyRho x y*earlyEY y 3 := by
  obtain ⟨ny,oy,dy⟩ := early_radau_denoms ss pp
  have yy (j : ℕ) (hj : j=1 ∨ j=2) : earlyEY y j=0 := by
    rcases hj with rfl | rfl <;>
      norm_num [earlyEY,earlyYDirt,earlyYSelf] <;> field_simp [oy] <;> ring
  refine ⟨⟨?_,yy 1 (Or.inl rfl)⟩,⟨?_,yy 2 (Or.inr rfl)⟩,?_⟩
  · norm_num [earlyEX,earlyRho,earlyYDirt,earlyXY]
    field_simp [ny,oy,dy]
    ring
  · have rr :
        (2-3*y)*earlyEX x y 2 =
          2*x*(x-y)*(6*(x*y)-4*(x+y)+3) := by
      norm_num [earlyEX,earlyRho,earlyYDirt,earlyXY]
      field_simp [ny,oy,dy]
      ring
    apply (mul_left_cancel₀ dy : _)
    rw [rr,ss,pp]
    norm_num
  · have rr :
        (2-3*y)*(earlyEX x y 3-earlyRho x y*earlyEY y 3) =
          x*(x-y)*(15*(x*y)*(x+y)-10*(x+y)^2-2*(x*y)+8*(x+y)) := by
      norm_num [earlyEX,earlyEY,earlyRho,earlyYDirt,earlyYSelf,earlyXY]
      field_simp [ny,oy,dy]
      ring
    rw [ss,pp] at rr
    norm_num at rr
    exact sub_eq_zero.mp (rr.resolve_left dy)

variable {ι : Type*} [Fintype ι]

/-- The tied dirty row has two equal taps and pays E2, not E3. -/
theorem tied_dirty_birth (A : Matrix ι ι K) (o d : ι) (γ : K)
    (co : nodes A o=0) (cd : nodes A d=γ)
    (tap : ∀ v : ι→K, mat A v d=(γ/2)*(v o+v d)) :
    birth A 1 d=0 := by
  simp only [birth,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,tap,Pi.pow_apply,co,cd]
  norm_num
  ring

/-- Transfer the normalized early-row calculations to the physical
matrix, producing the native grade 2, 3 and 4 early premises. -/
theorem early_radau_birth (A : Matrix ι ι K) (o d ix iy : ι) (γ x y ax ay : K)
    (ss : x+y=6/5) (pp : x*y=3/10)
    (co : nodes A o=0) (cd : nodes A d=γ) (cx : nodes A ix=γ*x) (cy : nodes A iy=γ*y)
    (tapX : ∀ v : ι→K, mat A v ix=γ*(earlyRho x y*earlyYDirt y*v d+
      earlyXY x y*v iy+(1-x)*v ix+ax*v o))
    (tapY : ∀ v : ι→K, mat A v iy=γ*(earlyYDirt y*v d+earlyYSelf y*v iy+ay*v o))
    (h : ι→K) (ratio : h ix=earlyRho x y*h iy) :
    (∀ j, j=1 ∨ j=2 → birth A j ix=0 ∧ birth A j iy=0) ∧
    birth A 3 ix*h iy=birth A 3 iy*h ix := by
  have X (j : ℕ) (jp : 0<j) : birth A j ix=γ^(j+1)*earlyEX x y j := by
    simp only [birth,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,tapX,Pi.pow_apply,cd,cx,cy,co,
      zero_pow (Nat.ne_of_gt jp),mul_zero,add_zero]
    unfold earlyEX
    simp only [mul_pow,pow_succ γ]
    ring
  have Y (j : ℕ) (jp : 0<j) : birth A j iy=γ^(j+1)*earlyEY y j := by
    simp only [birth,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,tapY,Pi.pow_apply,cd,cy,co,
      zero_pow (Nat.ne_of_gt jp),mul_zero,add_zero]
    unfold earlyEY
    simp only [mul_pow,pow_succ γ]
    ring
  obtain ⟨a,b,c⟩ := early_radau_primitives ss pp
  constructor
  · intro j hj
    rw [X j (by omega),Y j (by omega)]
    rcases hj with rfl | rfl
    · simp [a.1,a.2]
    · simp [b.1,b.2]
  · rw [X 3 (by decide),Y 3 (by decide),c,ratio]
    ring

end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.early_radau_birth
#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.early_ratio_cardinal
#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.tied_dirty_birth
