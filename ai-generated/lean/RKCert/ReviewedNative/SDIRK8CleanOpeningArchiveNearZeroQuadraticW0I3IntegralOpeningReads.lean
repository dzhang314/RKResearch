module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortSignedScale
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightCoreIngress
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The integer deck uses actual openings and the paid three
q tapes. The two middle slots are deliberately not evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_W0_I3_integral_opening_reads (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let z:=C (a+b)
    let o:=C ((a+b)^3-9*(a+b))
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let l:=C (quadraticW0R0SmallDen:K)
    let s:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
    let w:=quadraticI3IntegerSlotWeights l s
    let p:=quadraticI3SlotScaledDeck w (quadraticI3ShortDeck u v q)
    let n:=quadraticI3SlotScaledOpenings w (quadraticI3ShortOpenings u q)
    let Q0:=quadraticTapeRead X z quadraticW0R0SmallTape
    let Q1:=13*quadraticTapeRead X z quadraticW0R1SmallTape
    let Q2:=13*quadraticTapeRead X z quadraticW0R2SmallTape
    p 0=⟨X*(4+o),2⟩ ∧ p 1=⟨X*(3+o),1⟩ ∧ p 2=⟨X*Q1,Q0⟩ ∧ p 5=⟨Q0-X*Q2,Q0⟩ ∧
    n=![4+o,3+o,Q1] ∧ (fun i=>2*archiveCleanForwardNumerator u i)=![4+o,-6+o,6-2*o] := by
  let z : K[X]:=C (a+b)
  let o : K[X]:=C ((a+b)^3-9*(a+b))
  let u : K[X]:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let l : K[X]:=C (quadraticW0R0SmallDen:K)
  let s : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let w:=quadraticI3IntegerSlotWeights l s
  let p:=quadraticI3SlotScaledDeck w (quadraticI3ShortDeck u v q)
  let n:=quadraticI3SlotScaledOpenings w (quadraticI3ShortOpenings u q)
  let Q0:=quadraticTapeRead X z quadraticW0R0SmallTape
  let Q1:=13*quadraticTapeRead X z quadraticW0R1SmallTape
  let Q2:=13*quadraticTapeRead X z quadraticW0R2SmallTape
  have h : (a+b)^3-9*(a+b)=2*a := by
    rw [mul_comm (2:K) a]
    exact (div_eq_iff (show (2:K)≠0 by norm_num)).mp (quadratic_coordinates_read a b ha hb).1
  have homega : o=2*(u-1) := by
    change C ((a+b)^3-9*(a+b))=2*(C (1+a)-1)
    rw [h,map_mul,map_ofNat,map_add,map_one]
    ring
  have r0 : l*q 0=Q0 := (quadratic_w0_r0_small_exact_read a b ha hb).symm
  have rd1 : Q1=l*(q 1).divX := quadratic_w0_i3_short_q1_exact a b ha hb
  have rd2 : Q2=l*(q 2).divX := quadratic_w0_i3_short_q2_exact a b ha hb
  obtain ⟨z1,z2⟩:=actual_quadratic_W0_short_input_zeros a b ha hb
  have x1 : (X:K[X])*(q 1).divX=q 1 := by
    have e:=X_mul_divX_add (q 1)
    rw [z1,map_zero,add_zero] at e
    exact e
  have x2 : (X:K[X])*(q 2).divX=q 2 := by
    have e:=X_mul_divX_add (q 2)
    rw [z2,map_zero,add_zero] at e
    exact e
  have r1 : l*q 1=(X:K[X])*Q1 := by rw [rd1,mul_left_comm X l,x1]
  have r2 : l*q 2=(X:K[X])*Q2 := by rw [rd2,mul_left_comm X l,x2]
  change p 0=⟨X*(4+o),2⟩ ∧ p 1=⟨X*(3+o),1⟩ ∧ p 2=⟨X*Q1,Q0⟩ ∧ p 5=⟨Q0-X*Q2,Q0⟩ ∧
    n=![4+o,3+o,Q1] ∧ (fun i=>2*archiveCleanForwardNumerator u i)=![4+o,-6+o,6-2*o]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (⟨2*(X*(1+u)),2*1⟩:Pair K[X])=⟨X*(4+o),2⟩
    rw [homega]
    congr 1 <;> ring
  · change (⟨1*(X*(1+2*u)),1*1⟩:Pair K[X])=⟨X*(3+o),1⟩
    rw [homega]
    congr 1 <;> ring
  · change (⟨l*q 1,l*q 0⟩:Pair K[X])=⟨X*Q1,Q0⟩
    rw [r1,r0]
  · change (⟨l*(q 0-q 2),l*q 0⟩:Pair K[X])=⟨Q0-X*Q2,Q0⟩
    rw [mul_sub,r0,r2]
  · funext i
    fin_cases i
    · change (2:K[X])*(1+u)=4+o
      rw [homega]
      ring
    · change (1:K[X])*(1+2*u)=3+o
      rw [homega]
      ring
    · exact rd1.symm
  · funext i
    fin_cases i
    · change (2:K[X])*(1+u)=4+o
      rw [homega]
      ring
    · change (2:K[X])*(u-4)= -6+o
      rw [homega]
      ring
    · change (2:K[X])*(5-2*u)=6-2*o
      rw [homega]
      ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
