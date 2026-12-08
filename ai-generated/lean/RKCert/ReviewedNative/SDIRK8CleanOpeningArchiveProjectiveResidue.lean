module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveProjectivePhysical
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveProjectiveWitness
public import RKCert.ReviewedNative.ValuationTwoClockProjective
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Force a literal projective witness at an arbitrary valuation
place. Fourth clocks and middle clocks need not be integral. A
vanishing strict residue is replaced only by its actual normalized
direction; no rank/cofactor/residue beta guard is assumed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective
open SmallProjectiveCubicCut RegularClock GradedPathHeight.MiddlePencil
open ShiftedWords CubicReads DelayedRatio Moment
open ArchiveQ0 ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

def projectiveCofactors (g u v : R) : Fin 4→R :=
  reducedCofactors g u v (archiveRawNormalizedR g u v)

theorem projective_cofactors_map (f : R→+*S) (g u v : R) :
    (fun i=>f (projectiveCofactors g u v i))=projectiveCofactors (f g) (f u) (f v) := by
  funext i
  fin_cases i <;> simp [projectiveCofactors,reducedCofactors,undo,residualCofactors,
    cut,rearGuard,archive_raw_normalized_R_map,map_ofNat]

private theorem cofactor_fit_of_map (f : R→+*S) (inj : Function.Injective f)
    {r : Fin 4→R} {p q : Pair R}
    (h : CofactorPairFits (fun i=>f (r i)) (archiveMapPair f p) (archiveMapPair f q)) :
    CofactorPairFits r p q := by
  constructor
  · apply inj
    simpa only [map_mul,archiveMapPair] using h.front0
  · apply inj
    simpa only [map_mul,archiveMapPair] using h.front1
  · apply inj
    simpa only [map_mul,archiveMapPair] using h.rear0
  · apply inj
    simpa only [map_mul,archiveMapPair] using h.rear1

end Ring

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_projective_cofactor_fit (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (p q : Pair K) (pf : p.fits (nodes A (F.spine.node 3)))
    (qf : q.fits (1-nodes A (F.spine.node 6))) :
    CofactorPairFits (projectiveCofactors g (F.t/g) (F.u/g)) p q := by
  let u:=F.t/g
  let v:=F.u/g
  let a:=nodes A (F.spine.node 3)
  let d:=1-nodes A (F.spine.node 6)
  let r:=archivePrimitiveCofactors g u v
  have guard : ratioGuard g u v≠0 :=
    (actual_clock_archived_four_minors F o lo ng hd clean sourceOnly opposite).1
  have rr : projectiveCofactors g u v=fun i=>g^2*r i :=
    archive_raw_reduced_primitive g u v guard
  have paid:=actual_scaled_archive_cofactors F o lo ng hd (ratioGuard g u v)⁻¹
  change r 1=a*r 0 ∧ r 2=d*r 0 ∧ r 3=(a*d)*r 0 at paid
  change p.x=p.z*a at pf
  change q.x=q.z*d at qf
  change CofactorPairFits (projectiveCofactors g u v) p q
  rw [rr]
  constructor
  · change p.x*(g^2*r 0)=p.z*(g^2*r 1)
    rw [pf,paid.1]
    ring
  · change p.x*(g^2*r 2)=p.z*(g^2*r 3)
    rw [pf,paid.2.1,paid.2.2]
    ring
  · change q.x*(g^2*r 0)=q.z*(g^2*r 2)
    rw [qf,paid.2.1]
    ring
  · change q.x*(g^2*r 1)=q.z*(g^2*r 3)
    rw [qf,paid.1,paid.2.2]
    ring

theorem actual_projective_residue_witness (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g) :
    Nonempty (FibreWitness (IsLocalRing.residue T G) (IsLocalRing.residue T U)
      (IsLocalRing.residue T V) (projectiveCofactors (IsLocalRing.residue T G)
        (IsLocalRing.residue T U) (IsLocalRing.residue T V))) := by
  let ρ:=IsLocalRing.residue T
  let f:=T.subtype
  have mg : f G=g:=gv
  have mu : f U=F.t/g:=uv
  have mv : f V=F.u/g:=vv
  obtain ⟨p,pfit,plive⟩:=integral_projective_pair T (nodes A (F.spine.node 3))
  obtain ⟨q,qfit,qlive⟩:=integral_projective_pair T (1-nodes A (F.spine.node 6))
  let P:=archiveMapPair f p
  let Q:=archiveMapPair f q
  have pf : P.fits (nodes A (F.spine.node 3)):=pfit
  have qf : Q.fits (1-nodes A (F.spine.node 6)):=qfit
  let M:=projectiveArchiveTable G U V p q []
  let C:=projectiveArchiveTable G U V p q [some 0]
  let H:=projectiveArchiveTable G U V p q [none]
  have mr : twoMap f M=projectiveArchiveTable g (F.t/g) (F.u/g) P Q [] := by
    simpa only [M,P,Q,mg,mu,mv,List.map_nil] using projective_table_map f G U V p q []
  have cr : twoMap f C=projectiveArchiveTable g (F.t/g) (F.u/g) P Q [some 0] := by
    simpa only [C,P,Q,mg,mu,mv,List.map_cons,List.map_nil,Option.map_some,map_zero] using
      projective_table_map f G U V p q [some 0]
  have hr : twoMap f H=projectiveArchiveTable g (F.t/g) (F.u/g) P Q [none] := by
    simpa only [H,P,Q,mg,mu,mv,List.map_cons,List.map_nil,Option.map_none] using
      projective_table_map f G U V p q [none]
  have geom:=actual_projective_geometry F o lo ng hd P Q pf qf
  dsimp only at geom
  rw [←mr,←cr,←hr] at geom
  obtain ⟨gateK,coordK,liveK⟩:=geom
  have inj : Function.Injective f:=fun a b e=>Subtype.ext e
  have gateT : Gates M C H:=gates_of_injective_map f inj gateK
  have liveT : ∃i j,H i j≠0:=by
    refine ⟨false,false,?_⟩
    intro gone
    apply liveK
    change f (H false false)=0
    rw [gone,map_zero]
  obtain ⟨Z,k,knz,scale,zlive,chart⟩:=normalize_projective_table T H liveT
  have gateZ : Gates M C Z := by
    have e:=gateT
    rw [scale] at e
    exact gates_of_strict_scale knz e
  have scaleK : twoMap f H=(fun i j=>f k*twoMap f Z i j) := by
    rw [scale]
    funext i j
    exact map_mul f _ _
  have kLive : f k≠0:=fun e=>knz (inj (e.trans (map_zero f).symm))
  have coordZ : OrderedCrossCoordinates (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5))
      (twoMap f M) (twoMap f C) (twoMap f Z) := by
    rw [scaleK] at coordK
    exact ordered_coordinates_of_strict_scale kLive coordK
  have zeroT (i j h l : Bool) : homDeckMinor G U V
      (projectiveDeck G U p q M C Z i j h l)=0 := by
    apply inj
    rw [map_zero,projective_deck_minor_map,mg,mu,mv]
    exact actual_projective_deck_zero F o lo ng hd clean sourceOnly opposite P Q pf qf
      (twoMap f M) (twoMap f C) (twoMap f Z) coordZ i j h l
  have rawK:=actual_projective_cofactor_fit F o lo ng hd clean sourceOnly opposite P Q pf qf
  have rawMapK : (fun i=>f (projectiveCofactors G U V i))=
      projectiveCofactors g (F.t/g) (F.u/g) := by
    rw [projective_cofactors_map,mg,mu,mv]
  have rawK' : CofactorPairFits (fun i=>f (projectiveCofactors G U V i)) P Q := by
    rw [rawMapK]
    exact rawK
  have rawT : CofactorPairFits (projectiveCofactors G U V) p q :=
    cofactor_fit_of_map f inj rawK'
  let p0:=archiveMapPair ρ p
  let q0:=archiveMapPair ρ q
  let Z0:=twoMap ρ Z
  have m0 : twoMap ρ M=projectiveArchiveTable (ρ G) (ρ U) (ρ V) p0 q0 [] := by
    simpa only [M,p0,q0,List.map_nil] using projective_table_map ρ G U V p q []
  have c0 : twoMap ρ C=projectiveArchiveTable (ρ G) (ρ U) (ρ V) p0 q0 [some 0] := by
    simpa only [C,p0,q0,List.map_cons,List.map_nil,Option.map_some,map_zero] using
      projective_table_map ρ G U V p q [some 0]
  have h0 : twoMap ρ H=projectiveArchiveTable (ρ G) (ρ U) (ρ V) p0 q0 [none] := by
    simpa only [H,p0,q0,List.map_cons,List.map_nil,Option.map_none] using
      projective_table_map ρ G U V p q [none]
  have literal0:=Gates.map ρ gateT
  rw [m0,c0,h0] at literal0
  have gate0:=Gates.map ρ gateZ
  rw [m0,c0] at gate0
  have chart0 : Z0=projectiveArchiveTable (ρ G) (ρ U) (ρ V) p0 q0 [none] ∨
      ∀ i j,projectiveArchiveTable (ρ G) (ρ U) (ρ V) p0 q0 [none] i j=0 := by
    rcases chart with same|small
    · left
      change twoMap ρ Z=_
      rw [same,h0]
    · right
      intro i j
      rw [←h0]
      exact small i j
  have raw0:=CofactorPairFits.map ρ rawT
  rw [projective_cofactors_map] at raw0
  have ordinary0 (i j h l : Bool) : homDeckMinor (ρ G) (ρ U) (ρ V)
      (projectiveDeck (ρ G) (ρ U) p0 q0
        (projectiveArchiveTable (ρ G) (ρ U) (ρ V) p0 q0 [])
        (projectiveArchiveTable (ρ G) (ρ U) (ρ V) p0 q0 [some 0]) Z0 i j h l)=0 := by
    have gone:=congrArg ρ (zeroT i j h l)
    rw [projective_deck_minor_map,map_zero,m0,c0] at gone
    exact gone
  exact ⟨⟨p0,q0,Z0,plive,qlive,zlive,literal0,gate0,chart0,raw0,ordinary0⟩⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective
