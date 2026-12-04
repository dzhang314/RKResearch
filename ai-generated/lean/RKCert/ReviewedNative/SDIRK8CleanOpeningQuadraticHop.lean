module

public import RKCert.ReviewedNative.SDIRK8NineOriginalOpeningLaws
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Transfer of a quadratic polynomial in the stage clock through one
strict step. It uses just the centered cubic equation and an actual
quadratic defect, not the value of either initial opening factor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open DelayedRatio
variable {I K : Type*} [Field K] [CharZero K]

def quadraticMark (a : Fin 3→K) (x : K) := a 0+a 1*x+a 2*x^2

/-- Polynomial obtained by integrating the quadratic from zero and
subtracting it. This only specifies its scalar coefficients. -/
def integratedStrictMark (a : Fin 3→K) (x : K) :=
  -(a 0)+(a 0-a 1)*x+(a 1/2-a 2)*x^2+(a 2/3)*x^3

theorem quadratic_hop (n : (I→K)→ₗ[K](I→K)) (h z : I→K)
    (seed : n z=h*z)
    (cube : (2:K) • n (h*(h*z))=n (n (n z))+h*n (n z))
    (a : Fin 3→K) (i : I) :
    let q:=rawDefect n h z 1
    let x:=1+h i
    n (fun j=>quadraticMark a (1+h j)*z j) i =
      integratedStrictMark a x*z i+
        (a 1/2+a 2*(1+x)/3)*q i+a 2/3*n q i := by
  let q:=rawDefect n h z 1
  change n (fun j=>quadraticMark a (1+h j)*z j) i =
    integratedStrictMark a (1+h i)*z i+
      (a 1/2+a 2*(1+(1+h i))/3)*q i+a 2/3*n q i
  have hq : q=z+(2:K) • (h*z)+(2:K) • n (n z)-h*(h*z) := by
    simp only [q,rawDefect,one_pow,one_smul,mul_one]
  have d:=congrFun hq i
  change q i=z i+2*(h i*z i)+2*n (n z) i-h i*(h i*z i) at d
  have nd:=congrArg (fun v=>n v i) hq
  simp only [map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at nd
  have c:=congrFun cube i
  change 2*n (h*(h*z)) i=n (n (n z)) i+h i*n (n z) i at c
  have sh : n (h*z) i=n (n z) i:=congrArg (fun v=>n v i) seed.symm
  have sz : n z i=h i*z i:=congrFun seed i
  rw [sh,sz] at nd
  have input : (fun j=>quadraticMark a (1+h j)*z j)=
      (a 0+a 1+a 2) • z+(a 1+2*a 2) • (h*z)+a 2 • (h*(h*z)) := by
    funext j
    change quadraticMark a (1+h j)*z j =
      (a 0+a 1+a 2)*z j+(a 1+2*a 2)*(h j*z j)+a 2*(h j*(h j*z j))
    unfold quadraticMark
    ring
  rw [input]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,integratedStrictMark]
  rw [sh,sz]
  linear_combination -(a 1/2+a 2*(1+(1+h i))/3)*d-(a 2/3)*nd+(2*a 2/3)*c

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
