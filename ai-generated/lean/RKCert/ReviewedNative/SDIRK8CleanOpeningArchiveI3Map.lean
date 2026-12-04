module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Ingress
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveWordMap
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The three-row omitted incidence is natural over commutative
rings, even when a clock pair or a cofactor maps to zero. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem bracket_B_map (f : R→+*S) (v q y e n : R) :
    f (archivedBE v q y e n)=archivedBE (f v) (f q) (f y) (f e) (f n) := by
  simp [archivedBE,archiveRearD,archiveSignedCoefficients,archiveBeta,archiveFeed,map_ofNat]

private theorem bracket_Z_map (f : R→+*S) (v q y e n : R) :
    f (archivedZE v q y e n)=archivedZE (f v) (f q) (f y) (f e) (f n) := by
  simp [archivedZE,archiveRearT,archiveRearP,archiveSignedCoefficients,archiveBeta,archiveFeed,map_ofNat]

private theorem forward_cubic_map (f : R→+*S) (a : Fin 3→R) (n q : R) :
    f (archiveForwardP a n q)=archiveForwardP (fun i=>f (a i)) (f n) (f q) := by
  simp [archiveForwardP,map_ofNat]

private theorem clean_coeff_map (f : R→+*S) (u : R) :
    (fun j=>f (archiveCleanForwardNumerator u j))=archiveCleanForwardNumerator (f u) := by
  funext j
  fin_cases j
  · simp [archiveCleanForwardNumerator]
  · simp [archiveCleanForwardNumerator,map_ofNat]
  · simp [archiveCleanForwardNumerator,map_ofNat]

private theorem before_fifth_map (f : R→+*S) (g v : R) (a : Fin 3→R) (ε : R)
    (pairs : Fin 6→Pair R) (rho : Pair R) (i j : Fin 3) :
    f (archiveParameterRow g v a ε pairs rho i.castSucc j)=
      archiveParameterRow (f g) (f v) (fun k=>f (a k)) (f ε)
        (fun k=>archiveMapPair f (pairs k)) (archiveMapPair f rho) i.castSucc j := by
  have h : i.castSucc≠(3:Fin 4) := Fin.castSucc_ne_last i
  fin_cases j <;> simp [archiveParameterRow,h,bracket_B_map,bracket_Z_map,
    forward_cubic_map,archive_nodalE_map,archive_nodalO_map,archiveMapPair]

/-- The literal incidence with omitted row 3 is compatible
with every coefficient ring homomorphism. -/
theorem archivePrimitiveI3_map (f : R→+*S) (g u v : R) (q : Fin 4→R) :
    f (archivePrimitiveI3 g u v q)=
      archivePrimitiveI3 (f g) (f u) (f v) (fun k=>f (q k)) := by
  have h : (fun i=>archiveMapPair f (archiveCofactorDeck g u v q i))=
      archiveCofactorDeck (f g) (f u) (f v) (fun k=>f (q k)) :=
    funext (archive_deck_map f g u v q)
  let a : Fin 3→Fin 3→R := fun i=>
    archiveParameterRow g v (archiveCleanForwardNumerator u) (2+4*u)
      (archiveCofactorDeck g u v q) ⟨0,0⟩ i.castSucc
  let b : Fin 3→Fin 3→S := fun i=>
    archiveParameterRow (f g) (f v) (archiveCleanForwardNumerator (f u)) (2+4*f u)
      (archiveCofactorDeck (f g) (f u) (f v) (fun k=>f (q k))) ⟨0,0⟩ i.castSucc
  have rows : (fun i j=>f (a i j))=b := by
    funext i j
    dsimp only [a,b]
    rw [before_fifth_map,clean_coeff_map,h]
    simp [archiveMapPair,map_ofNat]
  change f (incidenceDet a)=incidenceDet b
  have det : f (incidenceDet a)=incidenceDet (fun i j=>f (a i j)) := by
    simp only [incidenceDet,map_add,map_sub,map_mul]
  exact det.trans (congrArg incidenceDet rows)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
