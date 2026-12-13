module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftSelectedRead
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Replace only the three still symbolic limbs by independently
checked prefixes. The paid z¹ remainder is reused unchanged. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open IntegerPolyRootReplay (ZP)
open VerticalHistorical (i38JetMk i38_jet_mk_nil)

def QuadraticW0I3MiddleLeftCombinedPrefixFit (r : ZP) (j : Fin 4) : Prop :=
  (IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftOutputExpr j)).take 15=r

def quadraticW0I3MiddleLeftFullTape (r0 r2 r3 : ZP) : QuadraticTimeTapes :=
  ![r0,quadraticW0I3MiddleLeftOneRemainder,r2,r3]

theorem quadratic_W0_I3_left_tail_prefix (r0 r2 r3 : ZP)
    (h0 : QuadraticW0I3MiddleLeftCombinedPrefixFit r0 0)
    (h2 : QuadraticW0I3MiddleLeftCombinedPrefixFit r2 2)
    (h3 : QuadraticW0I3MiddleLeftCombinedPrefixFit r3 3) :
    quadraticTapePrefix 15 quadraticW0I3MiddleLeftSelectedTape=quadraticW0I3MiddleLeftFullTape r0 r2 r3 := by
  funext j
  fin_cases j
  · exact h0
  · rfl
  · exact h2
  · exact h3

theorem actual_quadratic_W0_I3_left_core_of_remaining_prefixes {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (r0 r2 r3 : ZP)
    (h0 : QuadraticW0I3MiddleLeftCombinedPrefixFit r0 0)
    (h2 : QuadraticW0I3MiddleLeftCombinedPrefixFit r2 2)
    (h3 : QuadraticW0I3MiddleLeftCombinedPrefixFit r3 3) :
    let m:=i38JetMk K 14
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    m (quadraticTapeRead X (C (a+b)) (quadraticW0I3MiddleLeftFullTape r0 r2 r3))=
      m (C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*quadraticI3LeftCore X u v (q 0) (q 2).divX) := by
  let m:=i38JetMk K 14
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  have nil : t^15=0 := i38_jet_mk_nil (K:=K) 14
  have hx : quadraticTapePrefix 15 quadraticW0I3MiddleLeftSelectedTape=quadraticW0I3MiddleLeftFullTape r0 r2 r3 :=
    quadratic_W0_I3_left_tail_prefix r0 r2 r3 h0 h2 h3
  have he : quadraticTapeRead t z (quadraticW0I3MiddleLeftFullTape r0 r2 r3)=
      quadraticTapeRead t z quadraticW0I3MiddleLeftSelectedTape := by
    rw [←hx]
    exact quadratic_tape_prefix_read_of_nil t z 15 quadraticW0I3MiddleLeftSelectedTape nil
  exact (((quadratic_tape_map m X (C (a+b)) (quadraticW0I3MiddleLeftFullTape r0 r2 r3)).trans he).trans
    (quadratic_tape_map m X (C (a+b)) quadraticW0I3MiddleLeftSelectedTape).symm).trans
    (actual_quadratic_W0_I3_left_selected_core_read a b ha hb)

theorem actual_quadratic_W0_I3_left_x_of_remaining_prefixes {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (r0 r2 r3 : ZP)
    (h0 : QuadraticW0I3MiddleLeftCombinedPrefixFit r0 0)
    (h2 : QuadraticW0I3MiddleLeftCombinedPrefixFit r2 2)
    (h3 : QuadraticW0I3MiddleLeftCombinedPrefixFit r3 3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (X:K[X])^16∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
      (quadraticI3ShortDeck u v q 3).x-X*quadraticTapeRead X (C (a+b)) (quadraticW0I3MiddleLeftFullTape r0 r2 r3) :=
  actual_quadratic_W0_I3_left_coordinate_of_core a b ha hb _
    (actual_quadratic_W0_I3_left_core_of_remaining_prefixes a b ha hb r0 r2 r3 h0 h2 h3).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
