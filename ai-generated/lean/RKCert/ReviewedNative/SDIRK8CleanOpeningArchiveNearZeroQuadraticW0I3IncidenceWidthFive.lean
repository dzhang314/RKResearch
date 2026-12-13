module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeMap
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact reduction of the paid W=0 incidence to one width-five
zero. X^11 is multiplied back in the original polynomial ring;
we never cancel it in a nilpotent quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark)
open VerticalHistorical (i38JetMk i38_jet_mk_zero_iff i38_jet_mk_nil)

variable {R U : Type*} [CommRing R] [CommRing U]

private theorem i3_opening_deck_map (f : R→+*U) (t o : R) (Q : Fin 3→R) :
    (fun i=>archiveMapPair f (quadraticI3IncidenceOpeningDeck t o Q i))=
      quadraticI3IncidenceOpeningDeck (f t) (f o) (fun i=>f (Q i)) := by
  funext i
  fin_cases i <;> simp [quadraticI3IncidenceOpeningDeck,archiveMapPair,map_ofNat]

private theorem i3_core_deck_map (f : R→+*U) (o : R) (Q : Fin 3→R) :
    (fun i=>archiveMapPair f (quadraticI3ExplicitCoreDeck o Q i))=
      quadraticI3ExplicitCoreDeck (f o) (fun i=>f (Q i)) := by
  funext i
  fin_cases i <;> simp [quadraticI3ExplicitCoreDeck,archiveMapPair,map_ofNat]

private theorem i3_core_n_map (f : R→+*U) (o : R) (Q : Fin 3→R) :
    (fun i=>f (quadraticI3IncidenceOpeningNumerators o Q i))=
      quadraticI3IncidenceOpeningNumerators (f o) (fun i=>f (Q i)) := by
  funext i
  fin_cases i <;> simp [quadraticI3IncidenceOpeningNumerators,map_ofNat]

private theorem i3_core_forward_map (f : R→+*U) (o : R) :
    (fun i=>f (quadraticI3IncidenceForward o i))=quadraticI3IncidenceForward (f o) := by
  funext i
  fin_cases i <;> simp [quadraticI3IncidenceForward,map_ofNat]

theorem quadratic_I3_explicit_core_map (f : R→+*U) (t d o : R)
    (Q : Fin 3→R) (V : Fin 6→R) (Lx Lz P F : R) :
    f (quadraticI3ExplicitCore t d o Q V Lx Lz P F)=
      quadraticI3ExplicitCore (f t) (f d) (f o) (fun j=>f (Q j)) (fun j=>f (V j))
        (f Lx) (f Lz) (f P) (f F) := by
  let Q':=fun j=>f (Q j)
  let V':=fun j=>f (V j)
  let p:=quadraticI3IncidenceOpeningDeck t o Q
  let p':=quadraticI3IncidenceOpeningDeck (f t) (f o) Q'
  let B:=quadraticI3ExplicitCoreDeck o Q
  let B':=quadraticI3ExplicitCoreDeck (f o) Q'
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let n':=quadraticI3IncidenceOpeningNumerators (f o) Q'
  let a:=quadraticI3IncidenceForward o
  let a':=quadraticI3IncidenceForward (f o)
  let row:=fun i=>quadraticI3ExplicitCoreRow t d (ordinaryPair B i).z (n i) (Q 0) (Q 2) Lx Lz P F
    (B (firstMark i)) (B (secondMark i)) a V
  let row':=fun i=>quadraticI3ExplicitCoreRow (f t) (f d) (ordinaryPair B' i).z (n' i) (Q' 0) (Q' 2)
    (f Lx) (f Lz) (f P) (f F) (B' (firstMark i)) (B' (secondMark i)) a' V'
  have hp : (fun i=>archiveMapPair f (p i))=p' := i3_opening_deck_map f t o Q
  have hB : (fun i=>archiveMapPair f (B i))=B' := i3_core_deck_map f o Q
  have hn : (fun i=>f (n i))=n' := i3_core_n_map f o Q
  have ha : (fun i=>f (a i))=a' := i3_core_forward_map f o
  have hm (i : Fin 3) : f (ordinaryPair B i).z=(ordinaryPair B' i).z := by
    change (ordinaryPair (fun j=>archiveMapPair f (B j)) i).z=(ordinaryPair B' i).z
    rw [hB]
  have hrow (i : Fin 3) : archiveMapPair f (row i)=row' i := by
    have e := quadratic_I3_explicit_core_row_map f t d (ordinaryPair B i).z (n i) (Q 0) (Q 2)
      Lx Lz P F (B (firstMark i)) (B (secondMark i)) a V
    change archiveMapPair f (row i)=_ at e
    rw [hm i,congrFun hn i,congrFun hB (firstMark i),congrFun hB (secondMark i),ha] at e
    exact e
  have hx (i : Fin 3) : f (row i).x=(row' i).x :=
    congrArg (fun q : Pair U=>q.x) (hrow i)
  have hz (i : Fin 3) : f (row i).z=(row' i).z :=
    congrArg (fun q : Pair U=>q.z) (hrow i)
  have hw (i j : Fin 3) : f (quadraticI3ShortWedge p n i j)=quadraticI3ShortWedge p' n' i j := by
    rw [quadratic_I3_short_wedge_map,hp,hn]
  change f (quadraticI3SignedShort (fun i=>(row i).x) (fun i=>(row i).z) (quadraticI3ShortWedge p n))=
    quadraticI3SignedShort (fun i=>(row' i).x) (fun i=>(row' i).z) (quadraticI3ShortWedge p' n')
  simp only [quadraticI3SignedShort,map_mul,map_sub,map_add,hx,hz,hw]

private theorem i3_opening_q_map (f : R→+*U) (n : ℕ) (t z : R) :
    (fun i=>f (quadraticW0I3IncidenceOpeningQ n t z i))=quadraticW0I3IncidenceOpeningQ n (f t) (f z) := by
  funext i
  fin_cases i <;> simp [quadraticW0I3IncidenceOpeningQ,quadratic_tape_map,map_ofNat]

theorem quadratic_W0_I3_short_core_map (f : R→+*U) (n : ℕ) (t z d : R) :
    f (quadraticW0I3IncidenceShortCore n t z d)=quadraticW0I3IncidenceShortCore n (f t) (f z) (f d) := by
  have hv : (fun i=>f (quadraticW0I3IncidencePowerRead n t z i))=
      quadraticW0I3IncidencePowerRead n (f t) (f z) := by
    funext i
    exact quadratic_tape_map f t z _
  simp only [quadraticW0I3IncidenceShortCore,quadratic_I3_explicit_core_map,
    i3_opening_q_map,hv,quadratic_tape_map,map_sub,map_mul,map_pow,map_ofNat]

theorem quadratic_W0_I3_short_core_clip (t z d : R) (nil : t^5=0) :
    quadraticW0I3IncidenceShortCore 16 t z d=quadraticW0I3IncidenceShortCore 5 t z d := by
  have nil16 : t^16=0 := by rw [show (16:ℕ)=5+11 from rfl,pow_add,nil,zero_mul]
  have eq (p : QuadraticTimeTapes) :
      quadraticTapeRead t z (quadraticTapePrefix 16 p)=quadraticTapeRead t z (quadraticTapePrefix 5 p) :=
    (quadratic_tape_prefix_read_of_nil t z 16 p nil16).trans
      (quadratic_tape_prefix_read_of_nil t z 5 p nil).symm
  have q : quadraticW0I3IncidenceOpeningQ 16 t z=quadraticW0I3IncidenceOpeningQ 5 t z := by
    simp only [quadraticW0I3IncidenceOpeningQ,eq]
  have v : quadraticW0I3IncidencePowerRead 16 t z=quadraticW0I3IncidencePowerRead 5 t z := by
    funext i
    exact eq _
  simp only [quadraticW0I3IncidenceShortCore,q,v,eq]

theorem actual_quadratic_I3_W0_of_short_core_width_five {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3)
    (zero : let m:=i38JetMk K 4
      quadraticW0I3IncidenceShortCore 5 (m X) (m (C (a+b))) (m (C (quadraticW0Den:K)))=0) :
    (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval
      (quadraticJetCentre b (quadraticLiteralJet a b)) := by
  let z0:=C (a+b)
  let d0:=C (quadraticW0Den:K)
  let P:=quadraticW0I3IncidenceShortCore 16 (X:K[X]) z0 d0
  let m5:=i38JetMk K 4
  let m16:=i38JetMk K 15
  have e5 : m5 P=0 := by
    calc
      _=quadraticW0I3IncidenceShortCore 16 (m5 X) (m5 z0) (m5 d0) :=
        quadratic_W0_I3_short_core_map m5 16 X z0 d0
      _=quadraticW0I3IncidenceShortCore 5 (m5 X) (m5 z0) (m5 d0) :=
        quadratic_W0_I3_short_core_clip _ _ _ (i38_jet_mk_nil (K:=K) 4)
      _=0 := zero
  have paid5 : (X:K[X])^5∣P := (i38_jet_mk_zero_iff (n:=4) P).mp e5
  have paid16 : (X:K[X])^16∣(X:K[X])^11*P := by
    obtain ⟨u,hu⟩:=paid5
    refine ⟨u,?_⟩
    rw [hu,←mul_assoc,←pow_add]
  have restored : m16 ((X:K[X])^11*P)=0 :=
    (i38_jet_mk_zero_iff (n:=15) _).mpr paid16
  have em : m16 P=quadraticW0I3IncidenceShortCore 16 (m16 X) (m16 z0) (m16 d0) :=
    quadratic_W0_I3_short_core_map m16 16 X z0 d0
  rw [map_mul,map_pow,em] at restored
  apply actual_quadratic_I3_W0_of_incidence_tape_zero a b ha hb
  exact (quadratic_W0_I3_tape_signed_factor (m16 X) (m16 z0) (m16 d0) (i38_jet_mk_nil (K:=K) 15)).trans restored

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
