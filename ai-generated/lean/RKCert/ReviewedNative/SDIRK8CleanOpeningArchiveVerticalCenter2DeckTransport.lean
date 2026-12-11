module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FactoredRows
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CubicDivisibility
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentJetCongruence
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Normalize the marked polynomial pairs along a formal diagonal path.
The formal X division and the actual principal-ideal witness are
different operations. Neither inverts an evaluated germ. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Deck
open Polynomial SmallProjectiveCubicCut ArchiveQ0 Moment Moment.PrincipalPower
open VerticalCenter2Suffix VerticalCenter2Model
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

variable {R S : Type*} [CommRing R] [CommRing S]

omit [CommRing R] in
private theorem pair_eq (a b : Pair R) (hx : a.x=b.x) (hz : a.z=b.z) : a=b := by
  cases a
  cases b
  simp_all

private theorem order_cases (j : Fin 6) : markOrder j=0 ∨ markOrder j=1 := by
  fin_cases j <;> decide

private theorem one_scale (p : Pair R) : archiveScalePair (1:R) p=p := by
  cases p
  simp only [archiveScalePair,one_mul]

private theorem map_scale (f : R→+*S) (x : R) (p : Pair R) :
    archiveMapPair f (archiveScalePair x p)=archiveScalePair (f x) (archiveMapPair f p) := by
  simp only [archiveMapPair,archiveScalePair,map_mul]

/-- At literal V=2, just the marked pairs 2,4,5 are needed.
The fifth index here is the rear clock pair, not the fifth row. -/
theorem center_two_marked_pair_zero (a u : R)
    (zero0 : archiveRawNormalizedR a u (2:R) 0=0)
    (zero1 : archiveRawNormalizedR a u (2:R) 1=0)
    (j : Fin 6) (marked : markOrder j=1) :
    archiveRawReducedDeck a u (2:R) j=⟨0,0⟩ := by
  let r:=archiveRawNormalizedR a u (2:R)
  let q:=reducedCofactors a u (2:R) r
  have r0 : r 0=0 := zero0
  have r1 : r 1=0 := zero1
  have q0 : q 0=0 := by
    change r 0=0
    exact r0
  have q1 : q 1=0 := by
    change a*rearGuard u*r 1+cut a u*r 0=0
    simp only [r0,r1,mul_zero,add_zero]
  have q2 : q 2=0 := by
    change a*rearGuard (2:R)*r 2+cut a (2:R)*r 0=0
    have guard : rearGuard (2:R)=0 := by simp [rearGuard]
    simp only [guard,r0,mul_zero,zero_mul,add_zero]
  have wedge : reducedFrontWedge a u r=(fun _ _=>0) := by
    funext k l
    simp only [reducedFrontWedge,subKernel,scaleKernel,r0,r1,zero_mul,sub_self]
  have middle : reducedMiddle a u (2:R) r false=⟨0,0⟩ := by
    simp [reducedMiddle,reducedRightRead,wedge,rightCross,ExteriorPencil.contract]
  fin_cases j
  · exact ((show markOrder (0:Fin 6)≠1 by decide) marked).elim
  · exact ((show markOrder (1:Fin 6)≠1 by decide) marked).elim
  · change (⟨q 1,q 0⟩:Pair R)=⟨0,0⟩
    rw [q1,q0]
  · exact ((show markOrder (3:Fin 6)≠1 by decide) marked).elim
  · exact middle
  · change (⟨q 0-q 2,q 0⟩:Pair R)=⟨0,0⟩
    simp only [q0,q2,sub_self]

noncomputable def literalDeckPath (G : R[X]) (u : R) : Fin 6→Pair R[X] :=
  archiveRawReducedDeck G (C u) ((X:R[X])+C (2:R))

theorem literal_deck_path_eval (G : R[X]) (u x : R) (j : Fin 6) :
    archiveMapPair (evalRingHom x) (literalDeckPath G u j)=
      archiveRawReducedDeck (G.eval x) u (x+2) j := by
  simpa only [literalDeckPath,coe_evalRingHom,eval_add,eval_C,eval_X] using
    archive_raw_reduced_deck_map (evalRingHom x) G (C u) ((X:R[X])+C (2:R)) j

noncomputable def divXPair (p : Pair R[X]) : Pair R[X] := ⟨p.x.divX,p.z.divX⟩

noncomputable def normalizedDeckPath (G : R[X]) (u : R) (j : Fin 6) : Pair R[X] :=
  if markOrder j=1 then divXPair (literalDeckPath G u j) else literalDeckPath G u j

private theorem split_X_pair (p : Pair R[X])
    (zero : archiveMapPair (evalRingHom (0:R)) p=⟨0,0⟩) :
    p=archiveScalePair (X:R[X]) (divXPair p) := by
  apply pair_eq
  · have h : p.x.coeff 0=0 := by
      rw [coeff_zero_eq_eval_zero]
      simpa only [archiveMapPair,coe_evalRingHom] using congrArg Pair.x zero
    change p.x=X*p.x.divX
    simpa only [h,C_0,add_zero] using (X_mul_divX_add p.x).symm
  · have h : p.z.coeff 0=0 := by
      rw [coeff_zero_eq_eval_zero]
      simpa only [archiveMapPair,coe_evalRingHom] using congrArg Pair.z zero
    change p.z=X*p.z.divX
    simpa only [h,C_0,add_zero] using (X_mul_divX_add p.z).symm

/-- This exact identity is in the polynomial ring. The actual
opposite opening is not identified with its residue or with X. -/
theorem literal_deck_path_split (G : R[X]) (u : R)
    (zero0 : archiveRawNormalizedR (G.eval 0) u (2:R) 0=0)
    (zero1 : archiveRawNormalizedR (G.eval 0) u (2:R) 1=0) :
    literalDeckPath G u=rescaleDeck (X:R[X]) (normalizedDeckPath G u) := by
  funext j
  rcases order_cases j with h|h
  · have notMark : markOrder j≠1 := by rw [h];exact Nat.zero_ne_one
    rw [rescaleDeck,h,pow_zero,normalizedDeckPath,ite_eq_right notMark,one_scale]
  · rw [rescaleDeck,h,pow_one,normalizedDeckPath,ite_eq_left h]
    apply split_X_pair
    rw [literal_deck_path_eval,zero_add]
    exact center_two_marked_pair_zero (G.eval 0) u zero0 zero1 j h

noncomputable def evalNormalizedDeckPath (G : R[X]) (u x : R) (j : Fin 6) : Pair R :=
  archiveMapPair (evalRingHom x) (normalizedDeckPath G u j)

theorem eval_deck_path_split (G : R[X]) (u x : R)
    (zero0 : archiveRawNormalizedR (G.eval 0) u (2:R) 0=0)
    (zero1 : archiveRawNormalizedR (G.eval 0) u (2:R) 1=0) :
    archiveRawReducedDeck (G.eval x) u (x+2)=rescaleDeck x (evalNormalizedDeckPath G u x) := by
  funext j
  rw [←literal_deck_path_eval G u x j,literal_deck_path_split G u zero0 zero1]
  simp only [rescaleDeck,evalNormalizedDeckPath]
  rw [map_scale,map_pow]
  simp only [coe_evalRingHom,eval_X]

def PairNear (η : R) (n : ℕ) (a b : Pair R) : Prop :=
  Near η n a.x b.x ∧ Near η n a.z b.z

theorem raw_deck_pair_near (η : R) (n : ℕ) (g h u v : R) (j : Fin 6)
    (near : Near η n g h) :
    PairNear η n (archiveRawReducedDeck g u v j) (archiveRawReducedDeck h u v j) := by
  let f:=jetMap η n
  have eq : f g=f h := (near_iff_jet η n g h).mp near
  have pairs : archiveMapPair f (archiveRawReducedDeck g u v j)=
      archiveMapPair f (archiveRawReducedDeck h u v j) := by
    rw [archive_raw_reduced_deck_map,archive_raw_reduced_deck_map,eq]
  exact ⟨(near_iff_jet η n _ _).mpr (congrArg Pair.x pairs),
    (near_iff_jet η n _ _).mpr (congrArg Pair.z pairs)⟩

/-- From an exact principal-power difference to a marked, actual
pair witness. This constructs the quotient without inverting eta. -/
private theorem lift_actual_pair (η : R) (j : Fin 6) (a b : Pair R)
    (near : PairNear η 3 a (archiveScalePair (η^markOrder j) b)) :
    ∃ p : Pair R,a=archiveScalePair (η^markOrder j) p ∧ PairNear η 2 p b := by
  rcases order_cases j with h|h
  · rw [h,pow_zero,one_scale] at near
    refine ⟨a,?_,near_shrink (by decide : 2≤3) near.1,near_shrink (by decide : 2≤3) near.2⟩
    rw [h,pow_zero,one_scale]
  · rw [h,pow_one] at near ⊢
    obtain ⟨kx,hx⟩:=near.1
    obtain ⟨kz,hz⟩:=near.2
    change a.x-η*b.x=η^3*kx at hx
    change a.z-η*b.z=η^3*kz at hz
    let p : Pair R:=⟨b.x+η^2*kx,b.z+η^2*kz⟩
    refine ⟨p,?_,⟨⟨kx,?_⟩,⟨kz,?_⟩⟩⟩
    · apply pair_eq
      · change a.x=η*(b.x+η^2*kx)
        linear_combination hx
      · change a.z=η*(b.z+η^2*kz)
        linear_combination hz
    · change b.x+η^2*kx-b.x=η^2*kx
      ring
    · change b.z+η^2*kz-b.z=η^2*kz
      ring

theorem rescale_deck_injective [IsDomain R] (η : R) (puncture : η≠0) :
    Function.Injective (rescaleDeck η : (Fin 6→Pair R)→Fin 6→Pair R) := by
  intro p q eq
  funext j
  have e:=congrFun eq j
  apply pair_eq
  · apply mul_left_cancel₀ (pow_ne_zero (markOrder j) puncture)
    simpa only [rescaleDeck,archiveScalePair] using congrArg Pair.x e
  · apply mul_left_cancel₀ (pow_ne_zero (markOrder j) puncture)
    simpa only [rescaleDeck,archiveScalePair] using congrArg Pair.z e

def centerTwoDefect (g u v : R) : R :=
  -g*verticalRest 2 v*archiveRawNormalizedR g u v 2

private theorem center_two_defect_map (f : R→+*S) (g u v : R) :
    f (centerTwoDefect g u v)=centerTwoDefect (f g) (f u) (f v) := by
  simp only [centerTwoDefect,map_mul,map_neg,vertical_rest_map,archive_raw_normalized_R_map]

/-- The actual deck matches the candidate after losing precisely
one proven principal factor on marked pair indices. The scalar
rear defect does not lose any order. -/
theorem actual_center_two_deck_transport (g u v a : R) (G : R[X])
    (origin : G.eval 0=a) (clean : u^2=1+2*u) (cubic : centerTwoCubic u a=0)
    (near : Near (v-2) 3 g (G.eval (v-2))) :
    ∃ p : Fin 6→Pair R,
      archiveRawReducedDeck g u v=rescaleDeck (v-2) p ∧
      (∀ j,PairNear (v-2) 2 (p j) (evalNormalizedDeckPath G u (v-2) j)) ∧
      Near (v-2) 3 (centerTwoDefect g u v) (centerTwoDefect (G.eval (v-2)) u v) := by
  let η:=v-2
  let h:=G.eval η
  have readV : η+2=v := by
    dsimp only [η]
    ring
  obtain ⟨r0,r1⟩:=VerticalCenter2Cross.exact_clean_raw_R01_zero_on_cubic u a clean cubic
  have zero0 : archiveRawNormalizedR (G.eval 0) u (2:R) 0=0 := by rwa [origin]
  have zero1 : archiveRawNormalizedR (G.eval 0) u (2:R) 1=0 := by rwa [origin]
  have split : archiveRawReducedDeck h u v=rescaleDeck η (evalNormalizedDeckPath G u η) := calc
    _=archiveRawReducedDeck h u (η+2) := by rw [readV]
    _=_:=eval_deck_path_split G u η zero0 zero1
  have fit (j : Fin 6) :
      ∃ p : Pair R,archiveRawReducedDeck g u v j=archiveScalePair (η^markOrder j) p ∧
        PairNear η 2 p (evalNormalizedDeckPath G u η j) := by
    have e:=raw_deck_pair_near η 3 g h u v j near
    rw [split] at e
    exact lift_actual_pair η j _ _ e
  let p (j : Fin 6):=Classical.choose (fit j)
  have pay (j : Fin 6) := Classical.choose_spec (fit j)
  refine ⟨p,funext (fun j=>(pay j).1),fun j=>(pay j).2,?_⟩
  let f:=jetMap η 3
  have same : f g=f h := (near_iff_jet η 3 _ _).mp near
  apply (near_iff_jet η 3 _ _).mpr
  change f (centerTwoDefect g u v)=f (centerTwoDefect h u v)
  rw [center_two_defect_map,center_two_defect_map,same]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Deck
