module

public import RKCert.ReviewedNative.SDIRKSixFlags
public import RKCert.SDIRK6Elimination
public import RKCert.ReviewedNative.RootedWordScalar

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSix
open RKResearch FiniteRootedTree
open scoped FiniteRootedTree Matrix
open RKCert.Paired.SDIRK.P6 -- Pure Mathlib scalar certificate only.
namespace Op
variable {K : Type*} [Field K] {s : ℕ}

def N (z:K) : Op K := .sub (.scale z .prim) .ident
def X (z:K) : Op K := .scale z .clock
def Q (z u:K) : Op K := .mul (.sub (X z) .ident) (.sub (X z) (.scale (1+u) .ident))
def J2 (z:K) : Op K := .mul (N z) (N z)
def Y (z:K) : Op K := .sub (.scale z .ident) (X z)
def D (u:K) : K := -2+u+4*u^2-u^3
def H (z u:K) : Op K := .sub (.scale (D u) (J2 z)) (.scale (3*u-2) (Q z u))
def first (z:K) (h:Op K) : Op K := .mul (J2 z) (.mul (N z) h)
def second (z v:K) (h:Op K) : Op K :=
  .mul (.sub (.mul (.sub (Y z) .ident) (.sub (Y z) (.scale (1+v) .ident))) (.scale 2 (J2 z)))
    (.mul (N z) h)

set_option maxHeartbeats 8000000 in
theorem zero_word [CharZero K] {A : Matrix (Fin s) (Fin s) K} {b : (Fin s → K)} (ho : HasOrder 6 A b)
    (z u v : K) : 720 * row b (eval A (first z (J2 z)) 1) = -zeroLaguerre z u v := by
  rw [expectation_eq ho _ (by simp [height,first,J2,N])]
  norm_num [expectation,foldTree,first,J2,N,zeroLaguerre,factorial,order,forestFactorial,PNat.mul_coe,PNat.add_coe,PNat.one_coe]
  ring

set_option maxHeartbeats 8000000 in
theorem first_word [CharZero K] {A : Matrix (Fin s) (Fin s) K} {b : (Fin s → K)} (ho : HasOrder 6 A b)
    (z u v : K) : 720 * row b (eval A (first z (H z u)) 1) = bridge1 z u v := by
  rw [expectation_eq ho _ (by simp [height,first,J2,N,H,Q,X])]
  norm_num [expectation,foldTree,first,J2,N,H,Q,X,D,bridge1,factorial,order,forestFactorial,PNat.mul_coe,PNat.add_coe,PNat.one_coe]
  ring

set_option maxHeartbeats 8000000 in
theorem second_word [CharZero K] {A : Matrix (Fin s) (Fin s) K} {b : (Fin s → K)} (ho : HasOrder 6 A b)
    (z u v : K) : 120 * row b (eval A (second z v (H z u)) 1) = bridge2 z u v := by
  rw [expectation_eq ho _ (by simp [height,second,J2,N,H,Q,X,Y])]
  norm_num [expectation,foldTree,second,J2,N,H,Q,X,Y,D,bridge2,factorial,order,forestFactorial,PNat.mul_coe,PNat.add_coe,PNat.one_coe]
  ring

end Op
end RKResearch.Certified.Graded.SDIRKSix

