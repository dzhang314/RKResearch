module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentCofactors
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2DeckTransport
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2DeckTransport
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Literal V=X at center zero and actual marked deck transport.
Formal division by X is made only after the constant pair is zero.
The actual marked factors are produced from principal-power
witnesses, not by inverting the possibly nonunit puncture. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
open Polynomial SmallProjectiveCubicCut ArchiveQ0 Moment Moment.PrincipalPower
open VerticalCenter2Suffix VerticalCenter2Deck VerticalCenter0Model VerticalCenter0Sparse
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck

variable {R S : Type*} [CommRing R] [CommRing S]

theorem center_zero_marked_pair_zero (a u : R)
    (zero0 : archiveRawNormalizedR a u (0:R) 0=0)
    (zero1 : archiveRawNormalizedR a u (0:R) 1=0)
    (j : Fin 6) (marked : markOrder j=1) :
    archiveRawReducedDeck a u (0:R) j=⟨0,0⟩ := by
  let r:=archiveRawNormalizedR a u (0:R)
  let q:=reducedCofactors a u (0:R) r
  have r0 : r 0=0 := zero0
  have r1 : r 1=0 := zero1
  have q0 : q 0=0 := r0
  have q1 : q 1=0 := by
    change a*rearGuard u*r 1+cut a u*r 0=0
    simp only [r0,r1,mul_zero,add_zero]
  have q2 : q 2=0 := by
    change a*rearGuard (0:R)*r 2+cut a (0:R)*r 0=0
    have guard : rearGuard (0:R)=0 := by simp [rearGuard]
    simp only [guard,r0,mul_zero,zero_mul,add_zero]
  have wedge : reducedFrontWedge a u r=(fun _ _=>0) := by
    funext k l
    simp only [reducedFrontWedge,subKernel,scaleKernel,r0,r1,zero_mul,sub_self]
  have middle : reducedMiddle a u (0:R) r false=⟨0,0⟩ := by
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

noncomputable def literalZeroDeckPath (G : R[X]) (u : R) : Fin 6→Pair R[X] :=
  archiveRawReducedDeck G (C u) (X:R[X])

theorem literal_zero_deck_path_eval (G : R[X]) (u x : R) (j : Fin 6) :
    archiveMapPair (evalRingHom x) (literalZeroDeckPath G u j)=
      archiveRawReducedDeck (G.eval x) u x j := by
  simpa only [literalZeroDeckPath,coe_evalRingHom,eval_C,eval_X] using
    archive_raw_reduced_deck_map (evalRingHom x) G (C u) (X:R[X]) j

noncomputable def normalizedZeroDeckPath (G : R[X]) (u : R) (j : Fin 6) : Pair R[X] :=
  if markOrder j=1 then divXPair (literalZeroDeckPath G u j) else literalZeroDeckPath G u j

theorem literal_zero_deck_path_split (G : R[X]) (u : R)
    (zero0 : archiveRawNormalizedR (G.eval 0) u (0:R) 0=0)
    (zero1 : archiveRawNormalizedR (G.eval 0) u (0:R) 1=0) :
    literalZeroDeckPath G u=rescaleDeck (X:R[X]) (normalizedZeroDeckPath G u) := by
  funext j
  rcases order_cases j with h|h
  · have notMark : markOrder j≠1 := by rw [h]; exact Nat.zero_ne_one
    rw [rescaleDeck,h,pow_zero,normalizedZeroDeckPath,ite_eq_right notMark,one_scale]
  · rw [rescaleDeck,h,pow_one,normalizedZeroDeckPath,ite_eq_left h]
    apply split_X_pair
    rw [literal_zero_deck_path_eval]
    exact center_zero_marked_pair_zero (G.eval 0) u zero0 zero1 j h

noncomputable def evalNormalizedZeroDeckPath (G : R[X]) (u x : R) (j : Fin 6) : Pair R :=
  archiveMapPair (evalRingHom x) (normalizedZeroDeckPath G u j)

theorem eval_zero_deck_path_split (G : R[X]) (u x : R)
    (zero0 : archiveRawNormalizedR (G.eval 0) u (0:R) 0=0)
    (zero1 : archiveRawNormalizedR (G.eval 0) u (0:R) 1=0) :
    archiveRawReducedDeck (G.eval x) u x=rescaleDeck x (evalNormalizedZeroDeckPath G u x) := by
  funext j
  rw [←literal_zero_deck_path_eval G u x j,literal_zero_deck_path_split G u zero0 zero1]
  simp only [rescaleDeck,evalNormalizedZeroDeckPath]
  rw [map_scale,map_pow]
  simp only [coe_evalRingHom,eval_X]

def centerZeroDefect (g u v : R) : R :=
  -g*verticalRest 0 v*archiveRawNormalizedR g u v 2

private theorem center_zero_defect_map (f : R→+*S) (g u v : R) :
    f (centerZeroDefect g u v)=centerZeroDefect (f g) (f u) (f v) := by
  simp only [centerZeroDefect,map_mul,map_neg,vertical_rest_map,archive_raw_normalized_R_map]

/-- Actual vs. formal marked pairs over the same ring: the
already paid second-order diagonal approximation loses precisely
one order on the three marked pairs, and none on the defect. -/
theorem actual_center_zero_deck_transport [IsDomain R] [CharZero R]
    (g u v a : R) (G : R[X]) (origin : G.eval 0=a)
    (clean : u^2=1+2*u) (cubic : centerZeroCubic u a=0)
    (near : Near v 3 g (G.eval v)) :
    ∃ p : Fin 6→Pair R,
      archiveRawReducedDeck g u v=rescaleDeck v p ∧
      (∀ j,PairNear v 2 (p j) (evalNormalizedZeroDeckPath G u v j)) ∧
      Near v 3 (centerZeroDefect g u v) (centerZeroDefect (G.eval v) u v) := by
  obtain ⟨r0,r1⟩:=exact_clean_center_zero_raw_R01_zero_on_cubic a u clean cubic
  have zero0 : archiveRawNormalizedR (G.eval 0) u (0:R) 0=0 := by rwa [origin]
  have zero1 : archiveRawNormalizedR (G.eval 0) u (0:R) 1=0 := by rwa [origin]
  have split:=eval_zero_deck_path_split G u v zero0 zero1
  have fit (j : Fin 6) :
      ∃ p : Pair R,archiveRawReducedDeck g u v j=archiveScalePair (v^markOrder j) p ∧
        PairNear v 2 p (evalNormalizedZeroDeckPath G u v j) := by
    have e:=raw_deck_pair_near v 3 g (G.eval v) u v j near
    rw [split] at e
    exact lift_actual_pair v j _ _ e
  let p (j : Fin 6):=Classical.choose (fit j)
  have pay (j : Fin 6) := Classical.choose_spec (fit j)
  refine ⟨p,funext (fun j=>(pay j).1),fun j=>(pay j).2,?_⟩
  let f:=jetMap v 3
  have same : f g=f (G.eval v) := (near_iff_jet v 3 _ _).mp near
  apply (near_iff_jet v 3 _ _).mpr
  change f (centerZeroDefect g u v)=f (centerZeroDefect (G.eval v) u v)
  rw [center_zero_defect_map,center_zero_defect_map,same]

/-- Read the first coefficient from the same transported slot 2
witness used for the other actual marked pairs. No unit is claimed. -/
theorem actual_center_zero_marked_R0_head (ρ : R→+*S) (g u v : R) (G : R[X])
    (small : ρ v=0) (p : Fin 6→Pair R)
    (scale : archiveRawReducedDeck g u v=rescaleDeck v p)
    (near : ∀ j,PairNear v 2 (p j) (evalNormalizedZeroDeckPath G u v j)) :
    archiveRawNormalizedR g u v 0=v*(p 2).z ∧
      ρ (p 2).z=ρ (((literalZeroDeckPath G u 2).z).coeff 1) := by
  have mark : markOrder (2:Fin 6)=1 := by decide
  have eq:=congrArg (fun b : Pair R=>b.z) (congrFun scale (2:Fin 6))
  change archiveRawNormalizedR g u v 0=v^markOrder (2:Fin 6)*(p 2).z at eq
  rw [mark,pow_one] at eq
  let r:=(literalZeroDeckPath G u (2:Fin 6)).z
  have read : (evalNormalizedZeroDeckPath G u v 2).z=r.divX.eval v := by
    change ((normalizedZeroDeckPath G u 2).z).eval v=_
    rw [normalizedZeroDeckPath,ite_eq_left mark]
    rfl
  have close : Near v 2 (p 2).z (r.divX.eval v) := by
    have e := (near (2:Fin 6)).2
    rwa [read] at e
  have same := residue_of_principal_near ρ v 2 (p 2).z _ small (by decide) close
  refine ⟨eq,same.trans ?_⟩
  calc
    _=(r.divX.map ρ).eval (ρ v) := by rw [eval_map_apply]
    _=_ := by rw [small,←coeff_zero_eq_eval_zero,coeff_map,coeff_divX]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
