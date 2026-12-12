module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueGateComparison

@[expose] public section

/-! The literal reduced q circuit commutes with the compared
five-slot gate path. No coefficient of an old lifted path is
identified, and no q value is numerically checked here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter1Sparse (centerOneRawReducedQ center_one_raw_reduced_q_map)
open VerticalCenter2Model (rawGate)

local instance : Fact (1<1031) := ⟨by decide⟩

variable {R S : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S]

theorem i38_monic_residue_rear_at_mk (f : R→+*S) (a u : R) (live : f a≠0)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (hp : (1031:S)=0) (orientation : f u=559) (root : centerOneCubic (559:S) (f a)=0) :
    let ϕ:=i38CubicMap (f a) hp root
    i38JetMap ϕ 4 i38CubicTimeRear=i38JetMk S 4 ((i38MonicRear a u).map f) := by
  let ϕ:=i38CubicMap (f a) hp root
  let m:=i38JetMk S 4
  let μ:=i38JetMap ϕ 4
  have D : ϕ i38CubicD=f (i38MonicScale a u) :=
    i38_cubic_map_D f a u live clean cubic hp orientation root
  have v : (i38MonicRear a u).map f=C (1:S)+C ((f (i38MonicScale a u))^2)*X := by
    simp [i38MonicRear]
  have dc : μ (constant (i38CubicD^2))=m (C ((ϕ i38CubicD)^2)) := by
    change i38JetMap ϕ 4 (constant (i38CubicD^2))=_
    rw [i38JetMap,i38_jet_lift_const,RingHom.comp_apply,RingHom.comp_apply,map_pow]
  have mc : μ generator=m X := by
    change i38JetMap ϕ 4 generator=_
    rw [i38JetMap,i38_jet_lift_gen]
  change μ i38CubicTimeRear=m ((i38MonicRear a u).map f)
  rw [i38CubicTimeRear,map_add,map_one,map_mul,dc,mc,v,←D]
  simp only [map_add,map_mul,C_1,map_one]

theorem i38_monic_residue_raw_q_at_mk (f : R→+*S) (a u : R) (live : f a≠0)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (hp : (1031:S)=0) (orientation : f u=559)
    (slope : IsUnit (i38MonicScale a u)) (root : centerOneCubic (559:S) (f a)=0)
    (literal : rawGate i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear=0)
    (i : Fin 4) :
    let ϕ:=i38CubicMap (f a) hp root
    i38JetMk S 4 ((centerOneRawReducedQ (i38MonicDiagonal a u 4) (C u) (i38MonicRear a u) i).map f)=
      i38JetMap ϕ 4 (centerOneRawReducedQ i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear i) := by
  let ϕ:=i38CubicMap (f a) hp root
  let G:=i38MonicDiagonal a u 4
  let V:=i38MonicRear a u
  let m:=i38JetMk S 4
  let μ:=i38JetMap ϕ 4
  let F:=m.comp (mapRingHom f)
  have compare : (X:S[X])^5∣G.map f-i38JetPoly ϕ i38CubicTimeDiagonal :=
    i38_actual_monic_residue_gate_comparison f a u live clean cubic hp orientation slope root literal
  have gm : F G=μ i38CubicTimeDiagonal := by
    change m (G.map f)=μ i38CubicTimeDiagonal
    rw [show μ i38CubicTimeDiagonal=m (i38JetPoly ϕ i38CubicTimeDiagonal) from
      i38_jet_map_read ϕ 4 i38CubicTimeDiagonal]
    exact (i38_jet_mk_eq_iff _ _).mpr compare
  have um : F (C u)=μ (559:I38CubicTime 4) := by
    change m ((C u).map f)=μ (559:I38CubicTime 4)
    rw [map_C,orientation]
    simp only [map_ofNat]
  have vm : F V=μ i38CubicTimeRear :=
    (i38_monic_residue_rear_at_mk f a u live clean cubic hp orientation root).symm
  change F (centerOneRawReducedQ G (C u) V i)=_
  rw [center_one_raw_reduced_q_map F,gm,um,vm,←center_one_raw_reduced_q_map μ]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
