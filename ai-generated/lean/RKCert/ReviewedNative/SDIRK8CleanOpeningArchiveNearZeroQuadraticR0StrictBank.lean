module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticScaledExterior
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The first signed W=0 column checkpoint, c2.a only. The
ordinary stock moment and alternating pair contraction become
short weights on a supplied right tape. The entire determinant,
all numerical powers, and both other residuals stay out. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open ArchiveQ0 (wedge basisMoment readTerminal)
open ArchiveQ0.FrontSlot (wordBasis)
open ArchiveQ0.ExteriorPencil (Kernels contract pairPush exteriorValue view)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (J baseHop reducedClock scaleKernel)
open IntegralWord (affine mass)

variable {R : Type*} [CommRing R]

def quadraticR0StrictMatrix (g : R) : Kernels R :=
  fun i j=>(mass (i.val+j.val+2):R)-g*(mass (i.val+j.val+1):R)

theorem quadratic_r0_strict_word_basis (g : R) :
    wordBasis g [none]=quadraticR0StrictMatrix g := by
  funext i j
  have e : i.val+1+j.val+1=i.val+j.val+2 := by omega
  simp only [wordBasis,quadraticR0StrictMatrix,List.map_cons,List.map_nil,affine,
    readTerminal,basisMoment,e]

def quadraticW0LeftJ (g a : R) : Kernels R :=
  quadraticSkew (g^4*(-4-4*a)) (g^3*(4+8*a)) (g^2*(-4*a))
    (g^2*(-12*a)) (g*(-4+8*a)) (4-4*a)

theorem quadratic_r0_left_J (g a : R) : J g (1+a)=quadraticW0LeftJ g a := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticW0LeftJ,quadraticSkew,J,view,wedge,baseHop,reducedClock,scaleKernel] <;> ring

def quadraticR0PairWeight (H P : Kernels R) (k l : Fin 4) : R :=
  contract (fun i j=>P i j*(H i k*H j l-H i l*H j k))

theorem quadratic_r0_exterior_projected (H P Q : Kernels R) :
    exteriorValue H P Q=contract (fun k l=>quadraticR0PairWeight H P k l*Q k l) := by
  let F:=fun (i j k l : Fin 4)=>P i j*(H i k*H j l-H i l*H j k)*Q k l
  calc
    _=contract (fun i j=>contract (F i j)) := by
      simp only [exteriorValue,pairPush]
      congr 1
      funext i j
      simp only [F,wedge,contract]
      ring
    _=contract (fun k l=>contract (fun i j=>F i j k l)) := by
      simp only [contract]
      ac_rfl
    _=_ := by
      congr 1
      funext k l
      simp only [quadraticR0PairWeight,F,contract]
      ring

/-- The doubled strict coordinate of the already signed column 2.
The right six scaled pair atoms and the diagonal are kept literal. -/
theorem quadratic_w0_column2_strict_double (g a d V₁ : R) (s : Fin 6→R) :
    2*(quadraticScaledColumns g (1+a) d V₁ s 2).a=
      -contract (fun k l=>
        (2*quadraticR0PairWeight (quadraticR0StrictMatrix g) (quadraticW0LeftJ g a) k l)*
          quadraticScaledW g s k l) := by
  change 2*((-1:R)*exteriorValue (wordBasis g [none]) (J g (1+a)) (quadraticScaledW g s))=_
  rw [quadratic_r0_strict_word_basis,quadratic_r0_left_J,quadratic_r0_exterior_projected]
  simp only [contract]
  ring

/-- Multiply a four-limb value by 2a=z³−9z without any quotient
division or extra multiplication of time tapes. -/
theorem quadratic_r0_omega_stencil (z q₀ q₁ q₂ q₃ : R) (hz : z^4=10*z^2-1) :
    (z^3-9*z)*(q₀+q₁*z+q₂*z^2+q₃*z^3)=
      (-q₁-q₃)+(-9*q₀-q₂)*z+(q₁+9*q₃)*z^2+(q₀+q₂)*z^3 := by
  have h5 : z^5=10*z^3-z := by
    calc
      z^5=z^4*z := pow_succ _ _
      _=_ := by rw [hz]; ring
  have h6 : z^6=99*z^2-10 := by
    calc
      z^6=z^5*z := pow_succ _ _
      _=10*z^4-z^2 := by rw [h5]; ring
      _=_ := by rw [hz]; ring
  calc
    _=q₀*(z^3-9*z)+q₁*(z^4-9*z^2)+q₂*(z^5-9*z^3)+q₃*(z^6-9*z^4) := by ring
    _=_ := by rw [hz,h5,h6]; ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
