module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectExpr
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRearGradeRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Opening row 0 coefficient of E in the graded BE term. Read powers
from the canonical bank, with no products between two varying tapes. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0I3IncidencePowerExpr (n : ℕ) (i : Fin 6) : QuadraticI3DefectExpr :=
  i3DAtom (quadraticTapePrefix n (quadraticW0PaidRemainders i))

def quadraticW0I3IncidenceQuinticTermExpr (n : ℕ) (i : Fin 6) : QuadraticI3DefectExpr :=
  let d : ℤ:=quadraticW0Den
  let p:=quadraticW0I3IncidencePowerExpr n
  (![i3DConst (d^5),i3DScale (d^4) (p 0),i3DScale (d^3) (p 1),
    i3DScale (d^2) (p 2),i3DScale d (p 3),p 4] : Fin 6→QuadraticI3DefectExpr) i

def quadraticI3IncidenceQuinticWeight (i : Fin 2) : Fin 6→ℤ :=
  (![![12,14,-54,-28,42,-10],![-4,-6,16,16,-12,2]] : Fin 2→Fin 6→ℤ) i

def quadraticI3IncidenceQLine (w : Fin 6→ℤ) (p : Fin 6→QuadraticI3DefectExpr) :
    QuadraticI3DefectExpr :=
  i3DAdd (i3DAdd (i3DAdd (i3DAdd (i3DAdd
    (i3DScale (w 0) (p 0)) (i3DScale (w 1) (p 1))) (i3DScale (w 2) (p 2)))
    (i3DScale (w 3) (p 3))) (i3DScale (w 4) (p 4))) (i3DScale (w 5) (p 5))

def quadraticW0I3IncidenceBE0OpenWeightExpr (n : ℕ) : QuadraticI3DefectExpr :=
  let p:=quadraticW0I3IncidenceQuinticTermExpr n
  let c1:=quadraticI3IncidenceQLine (quadraticI3IncidenceQuinticWeight 0) p
  let c2:=quadraticI3IncidenceQLine (quadraticI3IncidenceQuinticWeight 1) p
  i3DAdd (i3DShift 1 (i3DScale 2 c1))
    (i3DSub (i3DScale 2 c2) (i3DAffine 4 1 1 c2))

open SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

private theorem i3D_incidence_qLine_read (t z : R) (w : Fin 6→ℤ) (p : Fin 6→QuadraticI3DefectExpr) :
    i3DRead t z (quadraticI3IncidenceQLine w p)=
      (w 0:R)*i3DRead t z (p 0)+(w 1:R)*i3DRead t z (p 1)+(w 2:R)*i3DRead t z (p 2)+
        (w 3:R)*i3DRead t z (p 3)+(w 4:R)*i3DRead t z (p 4)+(w 5:R)*i3DRead t z (p 5) := by
  simp only [quadraticI3IncidenceQLine,i3D_add_read,i3D_scale_read]

private theorem i3D_incidence_quintic_term_read (t z : R) (n : ℕ) (i : Fin 6) :
    i3DRead t z (quadraticW0I3IncidenceQuinticTermExpr n i)=
      quadraticI3RearQuinticTerms (quadraticW0Den:R)
        (fun j=>quadraticTapeRead t z (quadraticTapePrefix n (quadraticW0PaidRemainders j))) i := by
  fin_cases i <;>
    simp [quadraticW0I3IncidenceQuinticTermExpr,quadraticW0I3IncidencePowerExpr,quadraticI3RearQuinticTerms,
      i3D_const_read,i3D_scale_read,i3D_atom_read,Int.cast_pow,Int.cast_natCast]

theorem quadratic_W0_I3_incidence_BE0_open_weight_read (t z : R) (n : ℕ) (rel : z^4=10*z^2-1) :
    let P:=fun i=>quadraticTapeRead t z (quadraticTapePrefix n (quadraticW0PaidRemainders i))
    let c:=quadraticI3GradedRearQuintic (quadraticW0Den:R) P
    i3DRead t z (quadraticW0I3IncidenceBE0OpenWeightExpr n)=
      c 1*(2*t)+c 2*(2-t*(4+(z^3-9*z))) := by
  let P:=fun i=>quadraticTapeRead t z (quadraticTapePrefix n (quadraticW0PaidRemainders i))
  let c:=quadraticI3GradedRearQuintic (quadraticW0Den:R) P
  let p:=quadraticW0I3IncidenceQuinticTermExpr n
  let c1:=quadraticI3IncidenceQLine (quadraticI3IncidenceQuinticWeight 0) p
  let c2:=quadraticI3IncidenceQLine (quadraticI3IncidenceQuinticWeight 1) p
  have e1 : i3DRead t z c1=c 1 := by
    simp only [c1,i3D_incidence_qLine_read,p,i3D_incidence_quintic_term_read]
    simp [P,c,quadraticI3IncidenceQuinticWeight,quadraticI3GradedRearQuintic]; ring
  have e2 : i3DRead t z c2=c 2 := by
    simp only [c2,i3D_incidence_qLine_read,p,i3D_incidence_quintic_term_read]
    simp [P,c,quadraticI3IncidenceQuinticWeight,quadraticI3GradedRearQuintic]; ring
  change i3DRead t z (i3DAdd (i3DShift 1 (i3DScale 2 c1))
    (i3DSub (i3DScale 2 c2) (i3DAffine 4 1 1 c2)))=c 1*(2*t)+c 2*(2-t*(4+(z^3-9*z)))
  simp only [i3D_add_read,i3D_shift_read,i3D_sub_read,i3D_scale_read,i3D_affine_read t z rel,
    pow_one,Int.cast_ofNat,Int.cast_one,e1,e2]
  ring

theorem quadratic_W0_I3_incidence_BE0_open_weight_from_pair (t z : R) (n : ℕ)
    (rel : z^4=10*z^2-1) (x : Pair R) (hx : x=⟨t*(4+(z^3-9*z)),2⟩) :
    let P:=fun i=>quadraticTapeRead t z (quadraticTapePrefix n (quadraticW0PaidRemainders i))
    let c:=quadraticI3GradedRearQuintic (quadraticW0Den:R) P
    i3DRead t z (quadraticW0I3IncidenceBE0OpenWeightExpr n)=
      c 1*(t*x.z)+c 2*(x.z-x.x) := by
  rw [hx]
  simpa only [mul_comm t (2 : R)] using (quadratic_W0_I3_incidence_BE0_open_weight_read t z n rel)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
