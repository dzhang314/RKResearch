module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentParameterHeads
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOpeningAdapter
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The actual normalized four-column kernels for the generic,
opposite-half, opposite-one and opposite-zero charts. These are
field-level ingress statements only: valuation integrality is
not assumed or asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open GradedPathHeight ShiftedWords

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def frontA (u : K) := (2+6*u)⁻¹*(2-4*u)
def frontB (u : K) := (2+6*u)⁻¹*(4*u-8)
def fourthAlpha (F : Frame A b g) (x : K) :=x*nodes A (F.spine.node 3)
def fourthDelta (F : Frame A b g) (x : K) :=x*(1-nodes A (F.spine.node 6))

omit [CharZero K] in
theorem reciprocal_ne_zero (x g : K) (hx : x*g=1) : x≠0 := by
  intro h
  exact zero_ne_one (by simpa only [h,zero_mul] using hx)

theorem actual_normalized_moment_pencil (F : Frame A b g) (o : HasOrder 8 A b)
    (ends : F.Ends) (x u v kr : K) (h : Head4 K)
    (hx : x*g=1) (ht : g*u=F.t) (hv : g*v=F.u)
    (clean : u^2=1+2*u) (front : 2+6*u≠0)
    (rear : scaleHead kr (signedHead x v)=h) :
    Realized x (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5)) (physicalEdge F x)
      (positiveBase x (frontHead x (frontA u) (frontB u)))
      (leftShift (fourthAlpha F x) (frontHead x (frontA u) (frontB u)))
      (positiveBase x h) (rightShift (fourthDelta F x) h) := by
  have norm : (2+6*u)⁻¹*(2+6*u)=1:=inv_mul_cancel₀ front
  have p:=actual_shifted_moment_pencil F o ends x u v (2+6*u)⁻¹ kr hx ht hv
  dsimp only at p
  rw [clean_normalized_front x u _ clean norm,rear] at p
  exact p

def actualChartCols (x u : K) (h rh rz : Head4 K) : FourCols K :=
  chartCols x (frontA u) (frontB u) h rh rz

theorem actual_simple_moment_kernel (F : Frame A b g) (o : HasOrder 8 A b)
    (ends : F.Ends) (x u v : K) (hx : x*g=1) (ht : g*u=F.t) (hv : g*v=F.u)
    (clean : u^2=1+2*u) (front : 2+6*u≠0)
    (np0 : headP0 v≠0) (np1 : headP1 v≠0) :
    let h:=simpleHead x v
    Kernel (actualChartCols x u h (simpleRhat x v) h.shift)
      (physicalKernel x (1-fourthAlpha F x) (x*(headP1 v/headP0 v)) (1-fourthDelta F x)) := by
  have p:=actual_normalized_moment_pencil F o ends x u v (headP0 v)⁻¹
    (simpleHead x v) hx ht hv clean front (normalize_simple_head x v np0)
  exact simple_chart_kernel p (simple_remainder x v np0 np1) (reciprocal_ne_zero x g hx)

theorem actual_half_moment_kernel (F : Frame A b g) (o : HasOrder 8 A b)
    (ends : F.Ends) (x u v w : K) (hx : x*g=1) (ht : g*u=F.t) (hv : g*v=F.u)
    (clean : u^2=1+2*u) (front : 2+6*u≠0)
    (nv : v≠0) (n1 : v-1≠0) (coord : 2*v-1=x*w) :
    let h:=simpleHead x v
    Kernel (actualChartCols x u h (halfRhat v w) h.shift)
      (physicalKernel x (1-fourthAlpha F x) (x^2) (1-fourthDelta F x)) := by
  have np0 : headP0 v≠0:=by
    unfold headP0
    exact mul_ne_zero (mul_ne_zero (by norm_num : (2:K)≠0) (pow_ne_zero 2 nv)) n1
  have p:=actual_normalized_moment_pencil F o ends x u v (headP0 v)⁻¹
    (simpleHead x v) hx ht hv clean front (normalize_simple_head x v np0)
  exact simple_chart_kernel p (half_remainder x v w nv n1 coord) (reciprocal_ne_zero x g hx)

theorem actual_one_moment_kernel (F : Frame A b g) (o : HasOrder 8 A b)
    (ends : F.Ends) (x u v : K) (hx : x*g=1) (ht : g*u=F.t) (hv : g*v=F.u)
    (clean : u^2=1+2*u) (front : 2+6*u≠0)
    (nv : v≠0) (nc : 2*v-1≠0) (n2 : v-2≠0) :
    let w:=oneW x v
    let q:=oneQ x v
    let t:=oneT x v
    let delta:=fourthDelta F x
    Kernel (actualChartCols x u (oneHead w q) (oneRhat q) (oneRz w q t))
      (physicalKernel x (1-fourthAlpha F x) (oneLam x w q delta) (oneNu w delta)) := by
  have nx:=reciprocal_ne_zero x g hx
  have np1 : headP1 v≠0:=by
    unfold headP1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-2:K)≠0) nv) nc) n2
  have p:=actual_normalized_moment_pencil F o ends x u v (x*headP1 v)⁻¹
    (oneHead (oneW x v) (oneQ x v)) hx ht hv clean front (normalize_one_head x v nx np1)
  exact one_chart_kernel p (one_parameter_relation x v nx nv nc n2) nx

theorem actual_zero_moment_kernel (F : Frame A b g) (o : HasOrder 8 A b)
    (ends : F.Ends) (x u v : K) (hx : x*g=1) (ht : g*u=F.t) (hv : g*v=F.u)
    (clean : u^2=1+2*u) (front : 2+6*u≠0)
    (n1 : v-1≠0) (n2 : v-2≠0) (nc : 2*v-1≠0) :
    let t:=zeroT x v
    let q:=zeroQ x v
    let delta:=fourthDelta F x
    Kernel (actualChartCols x u (zeroHead t q) (zeroRhat q) (zeroRz x (zeroK v)))
      (physicalKernel x (1-fourthAlpha F x) (zeroLam x q delta) (zeroNu t q delta)) := by
  have nx:=reciprocal_ne_zero x g hx
  have p:=actual_normalized_moment_pencil F o ends x u v (2*headP2 v*x^2)⁻¹
    (zeroHead (zeroT x v) (zeroQ x v)) hx ht hv clean front (normalize_zero_head x v nx n1 n2)
  exact zero_chart_kernel p (zero_parameter_relation x v nx n1 n2 nc) nx

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
