module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentRealized
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Stable right chart bases. Instead of dividing by a potentially
small coefficient, multiply the actual second right leg by the paid
unit 1-xw or 2-xq. All identities are division-free; the physical
middle realization is retained through the basis change. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R : Type*} [CommRing R]

theorem realized_scale_right_second {x c4 c5 edge : R} {l0 l1 r0 r1 : Head4 R}
    (p : Realized x c4 c5 edge l0 l1 r0 r1) (k : R) :
    Realized x c4 c5 edge l0 l1 r0 (scaleHead k r1) := by
  have h:=realized_right_rebase p 1 0 0 k
  have h0 : Head4.comb 1 r0 0 r1=r0:=by
    apply Head4.eq_fields
    all_goals simp [Head4.comb]
  have h1 : Head4.comb 0 r0 k r1=scaleHead k r1:=by
    apply Head4.eq_fields
    all_goals simp [Head4.comb,scaleHead]
  rw [h0,h1] at h
  exact h

theorem front_kernel_of_decomposition [IsDomain R]
    {x c4 c5 edge a b alpha lam nu gamma : R} {h rh rz r1 : Head4 R}
    (p : Realized x c4 c5 edge (positiveBase x (frontHead x a b))
      (leftShift alpha (frontHead x a b)) (positiveBase x h) r1)
    (eq : r1=Head4.comb 1 (Head4.comb lam rh nu rz) gamma (positiveBase x h))
    (nx : x≠0) :
    Kernel (zColumns x (positiveBase x (frontHead x a b))
      (leftStar x a b) (Head4.shift (frontHead x a b)) (positiveBase x h) rh rz)
      (physicalKernel x (1-alpha) lam nu) := by
  rw [front_shift_split] at p
  exact realized_kernel p eq nx

theorem simple_right_decomposition (delta lam : R) (h rh : Head4 R)
    (eq : rightRemainder h=scaleHead lam rh) :
    rightShift delta h=Head4.comb lam rh (1-delta) h.shift := by
  rw [rear_shift_split,eq]
  apply Head4.eq_fields
  all_goals
    simp only [Head4.comb,scaleHead]
    ring

/-- Generic and half-center kernels use the same exact right
remainder scale, with no nonzero premise on individual cofactors. -/
theorem simple_chart_kernel [IsDomain R] {x c4 c5 edge a b alpha delta lam : R}
    {h rh : Head4 R}
    (p : Realized x c4 c5 edge (positiveBase x (frontHead x a b))
      (leftShift alpha (frontHead x a b)) (positiveBase x h) (rightShift delta h))
    (eq : rightRemainder h=scaleHead lam rh) (nx : x≠0) :
    Kernel (zColumns x (positiveBase x (frontHead x a b))
      (leftStar x a b) (Head4.shift (frontHead x a b)) (positiveBase x h) rh h.shift)
      (physicalKernel x (1-alpha) lam (1-delta)) := by
  have z:=realized_zero p nx
  rw [front_shift_split,simple_right_decomposition delta lam h rh eq] at z
  exact moment_kernel x (1-alpha) lam (1-delta)
    (positiveBase x (frontHead x a b)) (leftStar x a b)
    (Head4.shift (frontHead x a b)) (positiveBase x h) rh h.shift z

def oneHead (w q : R) : Head4 R := ⟨w,1,q,0⟩
def oneRhat (q : R) : Head4 R := ⟨0,0,1,2*q⟩
def oneRz (w q t : R) : Head4 R := ⟨-1,0,0,-t*(1-2*w*q)⟩
def oneDen (x w : R) := 1-x*w
def oneLam (x w q delta : R) := oneDen x w+(1-delta)*(1-w*q)
def oneNu (w delta : R) := (1-delta)*w^2
def oneGamma (w delta : R) := (1-delta)*w

theorem one_shift_scaled (x w q t delta : R) (relation : q=w^2*t) :
    scaleHead (oneDen x w) (rightShift delta (oneHead w q))=
      Head4.comb 1 (Head4.comb (oneLam x w q delta) (oneRhat q)
        (oneNu w delta) (oneRz w q t)) (oneGamma w delta) (positiveBase x (oneHead w q)) := by
  rw [relation]
  apply Head4.eq_fields
  all_goals
    simp only [scaleHead,oneDen,rightShift,oneHead,Head4.comb,rightClockHead,
      Head4.shift,oneLam,oneRhat,oneNu,oneRz,oneGamma,positiveBase]
    ring

theorem one_basis_live [IsDomain R] (x w q delta : R) (nw : w≠0)
    (den : oneDen x w≠0) : oneLam x w q delta≠0 ∨ oneNu w delta≠0 := by
  by_cases h : oneNu w delta=0
  · unfold oneNu at h
    have eta : 1-delta=0:=(mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 nw)
    exact Or.inl (by simpa only [oneLam,eta,zero_mul,add_zero] using den)
  · exact Or.inr h

theorem one_chart_kernel [IsDomain R] {x c4 c5 edge a b alpha delta w q t : R}
    (p : Realized x c4 c5 edge (positiveBase x (frontHead x a b))
      (leftShift alpha (frontHead x a b)) (positiveBase x (oneHead w q))
      (rightShift delta (oneHead w q)))
    (relation : q=w^2*t) (nx : x≠0) :
    Kernel (zColumns x (positiveBase x (frontHead x a b))
      (leftStar x a b) (Head4.shift (frontHead x a b)) (positiveBase x (oneHead w q))
      (oneRhat q) (oneRz w q t))
      (physicalKernel x (1-alpha) (oneLam x w q delta) (oneNu w delta)) :=
  front_kernel_of_decomposition (realized_scale_right_second p (oneDen x w))
    (one_shift_scaled x w q t delta relation) nx

def zeroHead (t q : R) : Head4 R := ⟨t,q,1,0⟩
def zeroRhat (q : R) : Head4 R := ⟨0,0,q,2⟩
def zeroRz (x k : R) : Head4 R := ⟨-1,x*k,0,0⟩
def zeroDen (x q : R) := 2-x*q
def zeroLam (x q delta : R) := zeroDen x q+(1-delta)
def zeroNu (t q delta : R) := (1-delta)*q*t
def zeroGamma (q delta : R) := (1-delta)*q

/-- The zero chart uses twice the paper's normalized first alternate,
avoiding all divisions by two in the structural ring calculation. -/
theorem zero_shift_scaled (x t q k delta : R)
    (relation : 2*t-q^2=x*k*q*t) :
    scaleHead (zeroDen x q) (rightShift delta (zeroHead t q))=
      Head4.comb 1 (Head4.comb (zeroLam x q delta) (zeroRhat q)
        (zeroNu t q delta) (zeroRz x k)) (zeroGamma q delta) (positiveBase x (zeroHead t q)) := by
  apply Head4.eq_fields
  · simp only [scaleHead,zeroDen,rightShift,zeroHead,Head4.comb,rightClockHead,
      Head4.shift,zeroLam,zeroRhat,zeroNu,zeroRz,zeroGamma,positiveBase]
    ring
  · simp only [scaleHead,zeroDen,rightShift,zeroHead,Head4.comb,rightClockHead,
      Head4.shift,zeroLam,zeroRhat,zeroNu,zeroRz,zeroGamma,positiveBase]
    linear_combination (1-delta)*relation
  · simp only [scaleHead,zeroDen,rightShift,zeroHead,Head4.comb,rightClockHead,
      Head4.shift,zeroLam,zeroRhat,zeroNu,zeroRz,zeroGamma,positiveBase]
    ring
  · simp only [scaleHead,zeroDen,rightShift,zeroHead,Head4.comb,rightClockHead,
      Head4.shift,zeroLam,zeroRhat,zeroNu,zeroRz,zeroGamma,positiveBase]
    ring

theorem zero_basis_live [IsDomain R] (x t q delta : R) (nt : t≠0) (nq : q≠0)
    (den : zeroDen x q≠0) : zeroLam x q delta≠0 ∨ zeroNu t q delta≠0 := by
  by_cases h : zeroNu t q delta=0
  · unfold zeroNu at h
    have eq : (1-delta)*q=0:=(mul_eq_zero.mp h).resolve_right nt
    have eta : 1-delta=0:=(mul_eq_zero.mp eq).resolve_right nq
    exact Or.inl (by simpa only [zeroLam,eta,add_zero] using den)
  · exact Or.inr h

theorem zero_chart_kernel [IsDomain R] {x c4 c5 edge a b alpha delta t q k : R}
    (p : Realized x c4 c5 edge (positiveBase x (frontHead x a b))
      (leftShift alpha (frontHead x a b)) (positiveBase x (zeroHead t q))
      (rightShift delta (zeroHead t q)))
    (relation : 2*t-q^2=x*k*q*t) (nx : x≠0) :
    Kernel (zColumns x (positiveBase x (frontHead x a b))
      (leftStar x a b) (Head4.shift (frontHead x a b)) (positiveBase x (zeroHead t q))
      (zeroRhat q) (zeroRz x k))
      (physicalKernel x (1-alpha) (zeroLam x q delta) (zeroNu t q delta)) :=
  front_kernel_of_decomposition (realized_scale_right_second p (zeroDen x q))
    (zero_shift_scaled x t q k delta relation) nx

/-- Common scaling of the first right-alternative pair. This accounts
exactly for using twice the normalized zero-chart alternative. -/
theorem cofactor_first_pair_scale (k : R) (C : FourCols R) :
    let q:=cofactors C
    let r:=cofactors ⟨Vec3.scale k C.c0,Vec3.scale k C.c1,C.c2,C.c3⟩
    r.k0=k*q.k0 ∧ r.k1=k*q.k1 ∧ r.k2=k^2*q.k2 ∧ r.k3=k^2*q.k3 := by
  dsimp only [cofactors,Vec3.scale,det3]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
