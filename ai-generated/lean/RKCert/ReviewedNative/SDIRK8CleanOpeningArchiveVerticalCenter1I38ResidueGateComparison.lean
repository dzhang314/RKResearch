module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueTimePilot
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueCubicScalars
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38GateJetUnique

@[expose] public section

/-! A checked finite literal gate identifies only five slots of
the residue of the D-based formal path. The residue candidate
is never asserted to be an exact lifted or physical root. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter2Model (rawGate rawGatePoly raw_gate_map raw_gate_poly_map)

local instance : Fact (1<1031) := ⟨by decide⟩

noncomputable def i38CubicTimeRear : I38CubicTime 4 :=
  1+constant (i38CubicD^2)*generator

theorem i38_monic_scale_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (a u : R) : f (i38MonicScale a u)=i38MonicScale (f a) (f u) := by
  change f ((rawGatePoly u (1:R)).derivative.eval a)=
    (rawGatePoly (f u) (1:S)).derivative.eval (f a)
  rw [←eval_map_apply,←derivative_map,raw_gate_poly_map,map_one]

variable {R S : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S]

theorem i38_actual_monic_residue_gate_comparison (f : R→+*S) (a u : R) (live : f a≠0)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (hp : (1031:S)=0) (orientation : f u=559)
    (slope : IsUnit (i38MonicScale a u)) (root : centerOneCubic (559:S) (f a)=0)
    (literal : rawGate i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear=0) :
    let ϕ:=i38CubicMap (f a) hp root
    (X:S[X])^5∣(i38MonicDiagonal a u 4).map f-i38JetPoly ϕ i38CubicTimeDiagonal := by
  let ϕ:=i38CubicMap (f a) hp root
  let G:=(i38MonicDiagonal a u 4).map f
  let H:=i38JetPoly ϕ i38CubicTimeDiagonal
  let V:=(i38MonicRear a u).map f
  let m:=i38JetMk S 4
  let μ:=i38JetMap ϕ 4
  have D : ϕ i38CubicD=f (i38MonicScale a u) :=
    i38_cubic_map_D f a u live clean cubic hp orientation root
  have init := i38_monic_path_initials a u 4 (by decide) clean cubic
  have g₀ : G.eval 0=f a := by
    rw [←coeff_zero_eq_eval_zero]
    change ((i38MonicDiagonal a u 4).map f).coeff 0=f a
    rw [coeff_map,init.1]
  have h₀ : H.eval 0=f a := by
    have z : MonicCoefficientModel.coeff i38CubicTimeDiagonal (0:Fin 5)=i38CubicA := by
      rw [i38CubicTimeDiagonal,i38CubicTimeData,coeff_ofCoeffs]
      exact i38_cubic_G_zero_checked
    have h:=i38_jet_poly_coeff ϕ i38CubicTimeDiagonal (0:Fin 5)
    rw [z,i38_cubic_map_a (f a) hp root] at h
    change H.coeff 0=f a at h
    exact (coeff_zero_eq_eval_zero H).symm.trans h
  have v₀ : V.eval 0=1 := by
    rw [←coeff_zero_eq_eval_zero]
    change ((i38MonicRear a u).map f).coeff 0=1
    rw [coeff_map,init.2.2.1,map_one]
  have compat : V=C (1:S)+C ((f (i38MonicScale a u))^2)*X := by
    simp [V,i38MonicRear]
  have sg : IsUnit (i38MonicScale (f a) (559:S)) := by
    have e:=i38_monic_scale_map f a u
    rw [orientation] at e
    exact e ▸ slope.map f
  have gfit : (X:S[X])^5∣rawGate G (C (559:S)) V := by
    have e:=raw_gate_map (mapRingHom f) (i38MonicDiagonal a u 4) (C u) (i38MonicRear a u)
    change (rawGate (i38MonicDiagonal a u 4) (C u) (i38MonicRear a u)).map f=
      rawGate G ((C u).map f) V at e
    rw [map_C,orientation] at e
    have md:=map_dvd (mapRingHom f) (i38_monic_gate_five a u clean cubic)
    simpa only [map_pow,coe_mapRingHom,map_X,e] using md
  have mg : μ i38CubicTimeDiagonal=m H := i38_jet_map_read ϕ 4 i38CubicTimeDiagonal
  have mo : μ (559:I38CubicTime 4)=m (C (559:S)) := by
    simp only [map_ofNat]
  have dc : μ (constant (i38CubicD^2))=m (C ((ϕ i38CubicD)^2)) := by
    change i38JetMap ϕ 4 (constant (i38CubicD^2))=_
    rw [i38JetMap,i38_jet_lift_const,RingHom.comp_apply,RingHom.comp_apply,map_pow]
  have mc : μ generator=m X := by
    change i38JetMap ϕ 4 generator=_
    rw [i38JetMap,i38_jet_lift_gen]
  have mv : μ i38CubicTimeRear=m V := by
    rw [i38CubicTimeRear,map_add,map_one,map_mul,dc,mc,compat,←D]
    simp only [map_add,map_mul,C_1,map_one]
  have ml:=congrArg μ literal
  change μ (rawGate i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear)=
    μ (0:I38CubicTime 4) at ml
  rw [raw_gate_map,map_zero,mg,mo,mv] at ml
  have hfit : (X:S[X])^5∣rawGate H (C (559:S)) V := by
    apply (i38_jet_mk_zero_iff _).mp
    change m (rawGate H (C (559:S)) V)=0
    rw [raw_gate_map]
    exact ml
  exact i38_formal_gate_jet_unique (f a) 559 G H V 5 g₀ h₀ v₀ sg gfit hfit

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
