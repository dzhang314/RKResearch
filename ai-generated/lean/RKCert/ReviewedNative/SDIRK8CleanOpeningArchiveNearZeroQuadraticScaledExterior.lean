module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0SampleRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Integer scaling for the exact normalized exterior circuit.
Given V₁=dv, V₂=d²v², V₃=d³v³, keep the six cross products
of three cubic heads and the affine J kernel separate. The
stock signed residuals have scales d¹³,d¹³,d¹⁴. This identity
does not divide or require d to be a unit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open ArchiveQ0 (a0 a1 a2 rearGuard cut rearHop rearHead wedge)
open ArchiveQ0.ExteriorPencil (Kernels Y view)
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open RKResearch.Certified.PolynomialFourColumnGuard

variable {R : Type*} [CommRing R]

def quadraticSkew (a b c d e f : R) : Kernels R :=
  ![![0,a,b,c],![-a,0,d,e],![-b,-d,0,f],![-c,-e,-f,0]]

def quadraticScaledHeadA (d V₂ V₃ : R) : R := 2*(V₃-d*V₂)
def quadraticScaledHeadB (d V₁ V₂ V₃ : R) : R := -4*V₃+10*d*V₂-4*d^2*V₁
def quadraticScaledHeadHalfC (d V₁ V₂ V₃ : R) : R := V₃-4*d*V₂+5*d^2*V₁-2*d^3

def quadraticScaledWPairs (d V₁ V₂ V₃ : R) : Fin 6→R :=
  let a:=quadraticScaledHeadA d V₂ V₃
  let b:=quadraticScaledHeadB d V₁ V₂ V₃
  let c:=2*quadraticScaledHeadHalfC d V₁ V₂ V₃
  ![a^2,a*b,a*c,b^2,b*c,c^2]

def quadraticScaledW (g : R) (s : Fin 6→R) : Kernels R :=
  quadraticSkew (-(g^4)*s 0) (-(g^3)*s 1) (-(g^2)*s 2)
    (g^2*(s 2-s 3)) (-g*s 4) (-s 5)

def quadraticScaledJ (g d V₁ : R) : Kernels R :=
  scaleKernel 4 (quadraticSkew (-(g^4)*V₁) (g^3*(2*V₁-d)) (-(g^2)*(V₁-d))
    (3*g^2*(d-V₁)) (g*(2*V₁-3*d)) (2*d-V₁))

def quadraticScaledRearGuard (d V₁ V₂ V₃ : R) : R :=
  V₃*quadraticScaledHeadHalfC d V₁ V₂ V₃

theorem quadratic_scaled_rear_guard (d v : R) :
    quadraticScaledRearGuard d (d*v) (d^2*v^2) (d^3*v^3)=d^6*rearGuard v := by
  simp only [quadraticScaledRearGuard,quadraticScaledHeadHalfC,rearGuard]
  ring

theorem quadratic_scaled_J (g d v : R) :
    quadraticScaledJ g d (d*v)=scaleKernel d (J g v) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticScaledJ,quadraticSkew,scaleKernel,J,view,wedge,baseHop,reducedClock] <;> ring

private theorem quadratic_W_shape (g v : R) :
    W g v=quadraticScaledW g (![(a0 (1:R) v)^2,a0 (1:R) v*a1 (1:R) v,a0 (1:R) v*a2 v,
      (a1 (1:R) v)^2,a1 (1:R) v*a2 v,(a2 v)^2] : Fin 6→R) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticScaledW,quadraticSkew,W,view,wedge,rearHop,rearHead,a0,a1,a2] <;> ring

theorem quadratic_scaled_W (g d v : R) :
    quadraticScaledW g (quadraticScaledWPairs d (d*v) (d^2*v^2) (d^3*v^3))=scaleKernel (d^6) (W g v) := by
  have a : quadraticScaledHeadA d (d^2*v^2) (d^3*v^3)=d^3*a0 (1:R) v := by
    simp only [quadraticScaledHeadA,a0]
    ring
  have b : quadraticScaledHeadB d (d*v) (d^2*v^2) (d^3*v^3)=d^3*a1 (1:R) v := by
    simp only [quadraticScaledHeadB,a1]
    ring
  have c : 2*quadraticScaledHeadHalfC d (d*v) (d^2*v^2) (d^3*v^3)=d^3*a2 v := by
    simp only [quadraticScaledHeadHalfC,a2]
    ring
  rw [quadratic_W_shape]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticScaledWPairs,quadraticScaledW,quadraticSkew,scaleKernel,a,b,c] <;> ring

def quadraticColumnScale (d : R) : Fin 4→R := ![d,d,d^6,d^6]
def quadraticCofactorScale (d : R) : Fin 3→R := ![d^13,d^13,d^8]
def quadraticResidualScale (d : R) : Fin 3→R := ![d^13,d^13,d^14]

def quadraticScaledColumns (g u d V₁ : R) (s : Fin 6→R) : Fin 4→Segre.Col R :=
  let j:=quadraticScaledJ g d V₁
  let w:=quadraticScaledW g s
  ![Y g (J g u) j,scale (-1) (Y g (W g u) j),
    scale (-1) (Y g (J g u) w),Y g (W g u) w]

theorem quadratic_scaled_columns (g u d v V₁ V₂ V₃ : R) (s : Fin 6→R)
    (h₁ : V₁=d*v) (h₂ : V₂=d^2*v^2) (h₃ : V₃=d^3*v^3)
    (paid : s=quadraticScaledWPairs d V₁ V₂ V₃) (i : Fin 4) :
    quadraticScaledColumns g u d V₁ s i=scale (quadraticColumnScale d i) (normalized g u v i) := by
  have j : quadraticScaledJ g d V₁=scaleKernel d (J g v) := by rw [h₁,quadratic_scaled_J]
  have w : quadraticScaledW g s=scaleKernel (d^6) (W g v) := by
    rw [paid,h₁,h₂,h₃,quadratic_scaled_W]
  fin_cases i <;>
    simp [quadraticScaledColumns,quadraticColumnScale,normalized,j,w,Y_scale_right,scale] <;>
    congr 1 <;> ring

theorem quadratic_scaled_cofactors (d : R) (c : Fin 4→Segre.Col R) (i : Fin 3) :
    cofactors (fun j=>scale (quadraticColumnScale d j) (c j)) i.castSucc=
      quadraticCofactorScale d i*cofactors c i.castSucc := by
  fin_cases i <;>
    simp [quadraticColumnScale,quadraticCofactorScale,cofactors,Segre.det,scale] <;> ring

def quadraticScaledResidual (g u d V₁ G : R) (c : Fin 4→Segre.Col R) : Fin 3→R :=
  let p:=cofactors c
  ![p 0,g*rearGuard u*p 1+cut g u*p 0,g*G*p 2+g*(3*d-V₁)*p 0]

/-- Staged conclusion; the column proofs can be supplied after
small finite tape checks, without elaborating dense determinants. -/
theorem quadratic_scaled_residual (g u d v V₁ G : R) (c : Fin 4→Segre.Col R)
    (vRead : V₁=d*v) (gRead : G=d^6*rearGuard v)
    (cols : ∀ j : Fin 4,c j=scale (quadraticColumnScale d j) (normalized g u v j)) (i : Fin 3) :
    quadraticScaledResidual g u d V₁ G c i=quadraticResidualScale d i*quadraticNormalizedResidual g u v i := by
  let z:=normalized g u v
  have colEq : c=(fun j=>scale (quadraticColumnScale d j) (z j)) := funext cols
  have h (j : Fin 3) : cofactors c j.castSucc=quadraticCofactorScale d j*cofactors z j.castSucc := by
    rw [colEq]
    exact quadratic_scaled_cofactors d z j
  have h₀ : cofactors c 0=d^13*cofactors z 0 := h 0
  have h₁ : cofactors c 1=d^13*cofactors z 1 := h 1
  have h₂ : cofactors c 2=d^8*cofactors z 2 := h 2
  fin_cases i
  · exact h₀
  · change g*rearGuard u*cofactors c 1+cut g u*cofactors c 0=
      d^13*(g*rearGuard u*cofactors z 1+cut g u*cofactors z 0)
    rw [h₁,h₀]
    ring
  · change g*G*cofactors c 2+g*(3*d-V₁)*cofactors c 0=
      d^14*(g*rearGuard v*cofactors z 2+cut g v*cofactors z 0)
    rw [h₂,h₀,gRead,vRead,cut]
    ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
