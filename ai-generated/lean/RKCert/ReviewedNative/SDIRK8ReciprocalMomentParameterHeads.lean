module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentChartBasis
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The three normalized right heads in terms of the actual first
opening V and reciprocal x. The displayed guards are precisely the
field denominators, independent of any valuation conclusion. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K]

def headP0 (v : K) := 2*v^2*(v-1)
def headP1 (v : K) := -2*v*(2*v-1)*(v-2)
def headP2 (v : K) := (v-1)^2*(v-2)

theorem signed_head_parameters (x v : K) :
    signedHead x v=⟨headP0 v,headP1 v*x,2*headP2 v*x^2,0⟩ := by
  apply Head4.eq_fields
  · rfl
  · rfl
  · simp only [signedHead, headP2]
    ring
  · rfl

def simpleHead (x v : K) : Head4 K :=
  ⟨1,headP1 v/headP0 v*x,2*headP2 v/headP0 v*x^2,0⟩

theorem normalize_simple_head (x v : K) (nz : headP0 v≠0) :
    scaleHead (headP0 v)⁻¹ (signedHead x v)=simpleHead x v := by
  rw [signed_head_parameters]
  apply Head4.eq_fields
  · exact inv_mul_cancel₀ nz
  · simp only [scaleHead,simpleHead,div_eq_mul_inv]
    ring
  · simp only [scaleHead,simpleHead,div_eq_mul_inv]
    ring
  · simp only [scaleHead,simpleHead,mul_zero]

def simpleRhat (x v : K) : Head4 K :=
  ⟨0,0,1,4*headP2 v/headP1 v*x⟩

theorem simple_remainder (x v : K) (np0 : headP0 v≠0) (np1 : headP1 v≠0) :
    rightRemainder (simpleHead x v)=
      scaleHead (x*(headP1 v/headP0 v)) (simpleRhat x v) := by
  apply Head4.eq_fields
  · simp [rightRemainder,simpleHead,scaleHead,simpleRhat]
  · simp [rightRemainder,simpleHead,scaleHead,simpleRhat]
  · simp only [rightRemainder,simpleHead,scaleHead,simpleRhat,mul_one]
    ring
  · simp only [rightRemainder,simpleHead,scaleHead,simpleRhat]
    field_simp [np0,np1] <;> ring

def halfRhat (v w : K) : Head4 K :=
  ⟨0,0,(2-v)*w/(v*(v-1)),2*(v-1)*(v-2)/v^2⟩

theorem half_remainder [CharZero K] (x v w : K) (nv : v≠0) (n1 : v-1≠0)
    (coord : 2*v-1=x*w) :
    rightRemainder (simpleHead x v)=scaleHead (x^2) (halfRhat v w) := by
  have p1 : headP1 v/headP0 v=x*((2-v)*w/(v*(v-1))) := by
    calc
      _=-(2*v-1)*(v-2)/(v*(v-1)):=by
        unfold headP1 headP0
        field_simp [nv,n1] <;> ring
      _=_:=by rw [coord];ring
  have p2 : 4*headP2 v/headP0 v=2*(v-1)*(v-2)/v^2 := by
    unfold headP2 headP0
    field_simp [nv,n1] <;> ring
  apply Head4.eq_fields
  · simp [rightRemainder,simpleHead,scaleHead,halfRhat]
  · simp [rightRemainder,simpleHead,scaleHead,halfRhat]
  · simp only [rightRemainder,simpleHead,scaleHead,halfRhat,p1]
    ring
  · simp only [rightRemainder,simpleHead,scaleHead,halfRhat]
    calc
      _=(4*headP2 v/headP0 v)*x^2:=by ring
      _=_:=by rw [p2];ring

def oneW (x v : K) := headP0 v/(x*headP1 v)
def oneQ (x v : K) := 2*headP2 v*x/headP1 v
def oneT (x v : K) := -x^3*(2*v-1)*(v-2)^2/v^3

theorem normalize_one_head (x v : K) (nx : x≠0) (np : headP1 v≠0) :
    scaleHead (x*headP1 v)⁻¹ (signedHead x v)=oneHead (oneW x v) (oneQ x v) := by
  rw [signed_head_parameters]
  apply Head4.eq_fields
  · simp only [scaleHead,oneHead,oneW,div_eq_mul_inv]
    ring
  · change (x*headP1 v)⁻¹*(headP1 v*x)=1
    rw [mul_comm (headP1 v) x,inv_mul_cancel₀ (mul_ne_zero nx np)]
  · simp only [scaleHead,oneHead,oneQ]
    field_simp [nx,np] <;> ring
  · simp only [scaleHead,oneHead,mul_zero]

theorem one_parameter_relation [CharZero K] (x v : K) (nx : x≠0) (nv : v≠0)
    (nc : 2*v-1≠0) (n2 : v-2≠0) :
    oneQ x v=(oneW x v)^2*oneT x v := by
  unfold oneQ oneW oneT headP0 headP1 headP2
  field_simp [nx,nv,nc,n2] <;> ring

def zeroW (x v : K) := v/x
def zeroT (x v : K) := (zeroW x v)^2/((v-1)*(v-2))
def zeroQ (x v : K) := -zeroW x v*(2*v-1)/(v-1)^2
def zeroK (v : K) := (2*v^2-6*v+3)/((v-1)*(2*v-1))

theorem normalize_zero_head [CharZero K] (x v : K) (nx : x≠0) (n1 : v-1≠0) (n2 : v-2≠0) :
    scaleHead (2*headP2 v*x^2)⁻¹ (signedHead x v)=
      zeroHead (zeroT x v) (zeroQ x v) := by
  rw [signed_head_parameters]
  have hp : headP2 v≠0:=by unfold headP2;exact mul_ne_zero (pow_ne_zero 2 n1) n2
  apply Head4.eq_fields
  · simp only [scaleHead,zeroHead,zeroT,zeroW,headP0,headP2]
    field_simp [nx,n1,n2] <;> ring
  · simp only [scaleHead,zeroHead,zeroQ,zeroW,headP1,headP2]
    field_simp [nx,n1,n2] <;> ring
  · exact inv_mul_cancel₀ (mul_ne_zero
      (mul_ne_zero (by norm_num : (2:K)≠0) hp) (pow_ne_zero 2 nx))
  · simp only [scaleHead,zeroHead,mul_zero]

theorem zero_parameter_relation (x v : K) (nx : x≠0) (n1 : v-1≠0)
    (n2 : v-2≠0) (nc : 2*v-1≠0) :
    2*zeroT x v-(zeroQ x v)^2=x*zeroK v*zeroQ x v*zeroT x v := by
  unfold zeroT zeroQ zeroK zeroW
  field_simp [nx,n1,n2,nc] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
