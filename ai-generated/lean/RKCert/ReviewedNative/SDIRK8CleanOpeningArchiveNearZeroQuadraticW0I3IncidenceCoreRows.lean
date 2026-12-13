module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceWidthFive
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceWidthFive
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Independently clip the actual core A, Z and wedge observations.
This interface permits the one extra slot needed by Z.divX. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark)

variable {R U : Type*} [CommRing R] [CommRing U]

def quadraticW0I3IncidenceCoreRow (k : ℕ) (t z d : R) (i : Fin 3) : Pair R :=
  let o:=z^3-9*z
  let Q:=quadraticW0I3IncidenceOpeningQ k t z
  let V:=quadraticW0I3IncidencePowerRead k t z
  let B:=quadraticI3ExplicitCoreDeck o Q
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let r:=fun j p=>quadraticTapeRead t z (quadraticTapePrefix k (quadraticI3TapeDrop j p))
  quadraticI3ExplicitCoreRow t d (ordinaryPair B i).z (n i) (Q 0) (Q 2)
    (r 2 quadraticW0I3MiddleLeftCheckedTape) (r 2 quadraticW0I3MiddleLeftMassCheckedTape)
    (r 1 quadraticW0I3RightMassCheckedTape) (r 1 quadraticW0I3RightDefectPremixFinalTape)
    (B (firstMark i)) (B (secondMark i)) (quadraticI3IncidenceForward o) V

def quadraticW0I3IncidenceCoreWedge (k : ℕ) (t z : R) (i j : Fin 3) : R :=
  let o:=z^3-9*z
  let Q:=quadraticW0I3IncidenceOpeningQ k t z
  quadraticI3ShortWedge (quadraticI3IncidenceOpeningDeck t o Q)
    (quadraticI3IncidenceOpeningNumerators o Q) i j

theorem quadratic_W0_I3_short_core_rows (k : ℕ) (t z d : R) :
    quadraticW0I3IncidenceShortCore k t z d=
      quadraticI3SignedShort (fun i=>(quadraticW0I3IncidenceCoreRow k t z d i).x)
        (fun i=>(quadraticW0I3IncidenceCoreRow k t z d i).z) (quadraticW0I3IncidenceCoreWedge k t z) := rfl

theorem quadratic_W0_I3_core_row_map (f : R→+*U) (k : ℕ) (t z d : R) (i : Fin 3) :
    archiveMapPair f (quadraticW0I3IncidenceCoreRow k t z d i)=
      quadraticW0I3IncidenceCoreRow k (f t) (f z) (f d) i := by
  let o:=z^3-9*z
  let o':=(f z)^3-9*f z
  let Q:=quadraticW0I3IncidenceOpeningQ k t z
  let Q':=quadraticW0I3IncidenceOpeningQ k (f t) (f z)
  let V:=quadraticW0I3IncidencePowerRead k t z
  let V':=quadraticW0I3IncidencePowerRead k (f t) (f z)
  let B:=quadraticI3ExplicitCoreDeck o Q
  let B':=quadraticI3ExplicitCoreDeck o' Q'
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let n':=quadraticI3IncidenceOpeningNumerators o' Q'
  let r:=fun j p=>quadraticTapeRead t z (quadraticTapePrefix k (quadraticI3TapeDrop j p))
  let r':=fun j p=>quadraticTapeRead (f t) (f z) (quadraticTapePrefix k (quadraticI3TapeDrop j p))
  have ho : f o=o' := by simp only [o,o',map_sub,map_pow,map_mul,map_ofNat]
  have hQ : (fun j=>f (Q j))=Q' := i3_opening_q_map f k t z
  have hV : (fun j=>f (V j))=V' := by
    funext j
    exact quadratic_tape_map f t z _
  have hB : (fun j=>archiveMapPair f (B j))=B' := by
    change _=quadraticI3ExplicitCoreDeck o' Q'
    rw [←ho,←hQ]
    exact i3_core_deck_map f o Q
  have hn : (fun j=>f (n j))=n' := by
    change _=quadraticI3IncidenceOpeningNumerators o' Q'
    rw [←ho,←hQ]
    exact i3_core_n_map f o Q
  have ha : (fun j=>f (quadraticI3IncidenceForward o j))=quadraticI3IncidenceForward o' := by
    rw [←ho]
    exact i3_core_forward_map f o
  have hm : f (ordinaryPair B i).z=(ordinaryPair B' i).z := by
    change (ordinaryPair (fun j=>archiveMapPair f (B j)) i).z=(ordinaryPair B' i).z
    rw [hB]
  have hr (j : ℕ) (p : QuadraticTimeTapes) : f (r j p)=r' j p := quadratic_tape_map f t z _
  change archiveMapPair f (quadraticI3ExplicitCoreRow t d (ordinaryPair B i).z (n i) (Q 0) (Q 2)
      (r 2 quadraticW0I3MiddleLeftCheckedTape) (r 2 quadraticW0I3MiddleLeftMassCheckedTape)
      (r 1 quadraticW0I3RightMassCheckedTape) (r 1 quadraticW0I3RightDefectPremixFinalTape)
      (B (firstMark i)) (B (secondMark i)) (quadraticI3IncidenceForward o) V)=
    quadraticI3ExplicitCoreRow (f t) (f d) (ordinaryPair B' i).z (n' i) (Q' 0) (Q' 2)
      (r' 2 quadraticW0I3MiddleLeftCheckedTape) (r' 2 quadraticW0I3MiddleLeftMassCheckedTape)
      (r' 1 quadraticW0I3RightMassCheckedTape) (r' 1 quadraticW0I3RightDefectPremixFinalTape)
      (B' (firstMark i)) (B' (secondMark i)) (quadraticI3IncidenceForward o') V'
  rw [quadratic_I3_explicit_core_row_map,hm,congrFun hn i,congrFun hQ 0,congrFun hQ 2,
    congrFun hB (firstMark i),congrFun hB (secondMark i),ha,hV]
  simp only [hr]

theorem quadratic_W0_I3_core_wedge_map (f : R→+*U) (k : ℕ) (t z : R) (i j : Fin 3) :
    f (quadraticW0I3IncidenceCoreWedge k t z i j)=quadraticW0I3IncidenceCoreWedge k (f t) (f z) i j := by
  let o:=z^3-9*z
  let Q:=quadraticW0I3IncidenceOpeningQ k t z
  have ho : f o=(f z)^3-9*f z := by simp only [o,map_sub,map_pow,map_mul,map_ofNat]
  have hQ : (fun l=>f (Q l))=quadraticW0I3IncidenceOpeningQ k (f t) (f z) := i3_opening_q_map f k t z
  change f (quadraticI3ShortWedge (quadraticI3IncidenceOpeningDeck t o Q)
      (quadraticI3IncidenceOpeningNumerators o Q) i j)=_
  rw [quadratic_I3_short_wedge_map,i3_opening_deck_map,i3_core_n_map,ho,hQ]
  rfl

private theorem i3_core_prefixes (t z : R) (a b : ℕ) (ha : t^a=0) (hb : t^b=0) :
    (∀ p,quadraticTapeRead t z (quadraticTapePrefix a p)=quadraticTapeRead t z (quadraticTapePrefix b p)) ∧
      quadraticW0I3IncidenceOpeningQ a t z=quadraticW0I3IncidenceOpeningQ b t z ∧
      quadraticW0I3IncidencePowerRead a t z=quadraticW0I3IncidencePowerRead b t z := by
  have eq (p : QuadraticTimeTapes) :
      quadraticTapeRead t z (quadraticTapePrefix a p)=quadraticTapeRead t z (quadraticTapePrefix b p) :=
    (quadratic_tape_prefix_read_of_nil t z a p ha).trans
      (quadratic_tape_prefix_read_of_nil t z b p hb).symm
  refine ⟨eq,?_,?_⟩
  · simp only [quadraticW0I3IncidenceOpeningQ,eq]
  · funext j
    exact eq _

theorem quadratic_W0_I3_core_row_clip (t z d : R) (a b : ℕ) (ha : t^a=0) (hb : t^b=0) (i : Fin 3) :
    quadraticW0I3IncidenceCoreRow a t z d i=quadraticW0I3IncidenceCoreRow b t z d i := by
  obtain ⟨e,q,v⟩:=i3_core_prefixes t z a b ha hb
  simp only [quadraticW0I3IncidenceCoreRow,e,q,v]

theorem quadratic_W0_I3_core_wedge_clip (t z : R) (a b : ℕ) (ha : t^a=0) (hb : t^b=0) (i j : Fin 3) :
    quadraticW0I3IncidenceCoreWedge a t z i j=quadraticW0I3IncidenceCoreWedge b t z i j := by
  have q:=(i3_core_prefixes t z a b ha hb).2.1
  simp only [quadraticW0I3IncidenceCoreWedge,q]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
