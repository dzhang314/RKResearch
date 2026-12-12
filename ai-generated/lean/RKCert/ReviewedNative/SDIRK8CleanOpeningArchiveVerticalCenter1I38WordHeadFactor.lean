module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalWordTwoHead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual stripped word head at the exact center v=1 has
three row factors and a signed cubic Vandermonde. Only the two
ordinary q constants and six E/O readings remain in its residue. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair)

variable {R : Type*} [CommRing R]

def i38CenterOneHeadOpening (g u q₀ q₁ : R) : Fin 3→Pair R :=
  ![⟨g*(1+u),1⟩,⟨g*(1+2*u),1⟩,⟨q₁,q₀⟩]

def i38CenterOneHeadB (g : R) (p : Pair R) (E O : R) : R :=
  2*(g*p.z)*O+(2*(g*p.z)-(p.z-p.x))*E

def i38CenterOneWordHeadFactor (g u q₀ q₁ : R) (E O : Fin 3→R) : R :=
  let p:=i38CenterOneHeadOpening g u q₀ q₁
  let b (i : Fin 3):=i38CenterOneHeadB g (p i) (E i) (O i)
  let bracket:=archiveForwardP (historicalInternalForward u) 1 g*q₀-
    2*(1-g*(1+u))*(1-g*(1+2*u))*(q₀-q₁)
  let cross:=(-g*u)*(g*(1+u)*q₀-q₁)*(g*(1+2*u)*q₀-q₁)
  (historicalInternalEpsilon u)^2*12^3*g^3*bracket*cross*(b 0*b 1*b 2)

private theorem center_one_BE_head (T Y E O : R) :
    archivedBE (1:R) T Y E O=12*(2*T*O+(2*T-Y)*E) := by
  norm_num [archivedBE,archiveRearD,archiveBeta,archiveFeed,archiveSignedCoefficients] <;> ring

private theorem center_one_ZE_head (T Y E O : R) :
    archivedZE (1:R) T Y E O=T*Y*(12*(2*T*O+(2*T-Y)*E)) := by
  norm_num [archivedZE,archiveRearT,archiveRearP,archiveBeta,archiveFeed,
    archiveSignedCoefficients] <;> ring

private def headBaseRow (a : Fin 3→R) (g x z : R) : Fin 3→R :=
  ![archiveForwardP a x (g*z),z^2*(z-x),z*(z-x)^2]

private def headColumnScale (ε g : R) : Fin 3→R :=
  ![1,ε*g^2,ε*g]

private theorem head_row_at_one (a : Fin 3→R) (ε g : R) (p : Fin 6→Pair R) (i : Fin 3)
    (E O : R) (j : Fin 3) :
    let s:=ordinaryPair p i
    historicalRowWithWords g (1:R) a ε p i E O j=
      (12*i38CenterOneHeadB g s E O)*
        (headColumnScale ε g j*headBaseRow a g s.x s.z j) := by
  fin_cases j <;> simp [historicalRowWithWords,headColumnScale,headBaseRow,
    i38CenterOneHeadB,center_one_BE_head,center_one_ZE_head] <;> ring

private theorem head_columns_at_one (ε g : R) (M : Fin 3→Fin 3→R) :
    incidenceDet (fun i j=>headColumnScale ε g j*M i j)=
      ε^2*g^3*incidenceDet M := by
  simp [incidenceDet,headColumnScale]
  ring

private theorem cubic_first_column (A B C D : R) (z y : Fin 3→R) :
    incidenceDet (fun i=>![A*(z i)^3+B*(z i)^2*y i+C*z i*(y i)^2+D*(y i)^3,
      (z i)^2*y i,z i*(y i)^2])=
      (A*(z 0*z 1*z 2)+D*(y 0*y 1*y 2))*
        (z 0*y 1-z 1*y 0)*(z 0*y 2-z 2*y 0)*(z 1*y 2-z 2*y 1) := by
  simp [incidenceDet]
  ring

private def forwardHeadMiddle (a : Fin 3→R) (g : R) : R :=
  -6*(a 0-a 1)*g^2-2*(3*a 1-6*a 2)*g-6*a 2

private def forwardHeadMiddle₂ (a : Fin 3→R) (g : R) : R :=
  (3*a 1-6*a 2)*g+6*a 2

private theorem forward_head_basis (a : Fin 3→R) (g x z : R) :
    let y:=z-x
    archiveForwardP a x (g*z)=archiveForwardP a 1 g*z^3+
      forwardHeadMiddle a g*z^2*y+forwardHeadMiddle₂ a g*z*y^2-2*a 2*y^3 := by
  simp only [archiveForwardP,forwardHeadMiddle,forwardHeadMiddle₂]
  ring

private theorem head_base_det (a : Fin 3→R) (g : R) (p : Fin 3→Pair R) :
    let x (i : Fin 3):=(p i).x
    let z (i : Fin 3):=(p i).z
    let y (i : Fin 3):=z i-x i
    incidenceDet (fun i=>headBaseRow a g (x i) (z i))=
      (archiveForwardP a 1 g*(z 0*z 1*z 2)-2*a 2*(y 0*y 1*y 2))*
        (x 0*z 1-z 0*x 1)*(x 0*z 2-z 0*x 2)*(x 1*z 2-z 1*x 2) := by
  let x (i : Fin 3):=(p i).x
  let z (i : Fin 3):=(p i).z
  let y (i : Fin 3):=z i-x i
  let A:=archiveForwardP a 1 g
  let B:=forwardHeadMiddle a g
  let C:=forwardHeadMiddle₂ a g
  let D:=-2*a 2
  have row (i : Fin 3) : headBaseRow a g (x i) (z i)=
      ![A*(z i)^3+B*(z i)^2*y i+C*z i*(y i)^2+D*(y i)^3,
        (z i)^2*y i,z i*(y i)^2] := by
    funext j
    fin_cases j
    · change archiveForwardP a (x i) (g*(z i))=
        A*(z i)^3+B*(z i)^2*y i+C*z i*(y i)^2+D*(y i)^3
      have h:=forward_head_basis a g (x i) (z i)
      change _=A*(z i)^3+B*(z i)^2*y i+C*z i*(y i)^2-2*a 2*(y i)^3 at h
      rw [h]
      simp only [D]
      ring
    · rfl
    · rfl
  change incidenceDet (fun i=>headBaseRow a g (x i) (z i))=_
  rw [funext row,cubic_first_column A B C D z y]
  simp only [A,D,y]
  ring

private theorem center_one_head_opening_read (g u : R) (q : Fin 4→R) (i : Fin 3) :
    ordinaryPair (historicalSixPairs g u (1:R) q) i=i38CenterOneHeadOpening g u (q 0) (q 1) i := by
  fin_cases i <;> rfl

theorem i38_center_one_word_head_factor (g u : R) (q : Fin 4→R) (E O : Fin 3→R) :
    historicalInternalWordHead g u (1:R) q E O=i38CenterOneWordHeadFactor g u (q 0) (q 1) E O := by
  let p:=historicalSixPairs g u (1:R) q
  let s:=i38CenterOneHeadOpening g u (q 0) (q 1)
  let a:=historicalInternalForward u
  let ε:=historicalInternalEpsilon u
  let b (i : Fin 3):=i38CenterOneHeadB g (s i) (E i) (O i)
  have rows : (fun i=>historicalRowWithWords g (1:R) a ε p i (E i) (O i))=
      (fun i j=>(12*b i)*(headColumnScale ε g j*headBaseRow a g (s i).x (s i).z j)) := by
    funext i j
    have h:=head_row_at_one a ε g p i (E i) (O i) j
    have e : ordinaryPair p i=s i := center_one_head_opening_read g u q i
    simpa only [e,b] using h
  change incidenceDet (fun i=>historicalRowWithWords g (1:R) a ε p i (E i) (O i))=_
  rw [rows,incidenceDet_row_scale,head_columns_at_one,head_base_det]
  conv_rhs =>
    change ε^2*12^3*g^3*
      (archiveForwardP a 1 g*q 0-2*(1-g*(1+u))*(1-g*(1+2*u))*(q 0-q 1))*
      ((-g*u)*(g*(1+u)*q 0-q 1)*(g*(1+2*u)*q 0-q 1))*(b 0*b 1*b 2)
  have sx0 : (s 0).x=g*(1+u) := rfl
  have sx1 : (s 1).x=g*(1+2*u) := rfl
  have sx2 : (s 2).x=q 1 := rfl
  have sz0 : (s 0).z=1 := rfl
  have sz1 : (s 1).z=1 := rfl
  have sz2 : (s 2).z=q 0 := rfl
  have a2 : a 2=1 := rfl
  simp only [sx0,sx1,sx2,sz0,sz1,sz2,a2]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
