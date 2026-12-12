module

public import RKCert.ReviewedNative.ValuationTimeJetFromCoefficients
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueGateComparison

@[expose] public section

/-! The compared five-slot gate diagonal gives its three
front slots for the literal right pair. The rear polynomial
uses the same actual D² in both quotient widths. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter2Model (rawGate)

local instance : Fact (1<1031) := ⟨by decide⟩

noncomputable def i38CubicShortG : I38CubicTime 2 :=
  i38CubicTimeData 2 i38ResidueReplayG

noncomputable def i38CubicShortV : I38CubicTime 2 :=
  1+constant (i38CubicD^2)*generator

variable {R S : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S]

theorem i38_monic_residue_low_g_u_v (f : R→+*S) (a u : R) (live : f a≠0)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (hp : (1031:S)=0) (orientation : f u=559)
    (slope : IsUnit (i38MonicScale a u)) (root : centerOneCubic (559:S) (f a)=0)
    (literal : rawGate i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear=0) :
    let ϕ:=i38CubicMap (f a) hp root
    i38JetMk S 2 ((i38MonicDiagonal a u 4).map f)=i38JetMap ϕ 2 i38CubicShortG ∧
      i38JetMk S 2 ((C u).map f)=i38JetMap ϕ 2 (559:I38CubicTime 2) ∧
      i38JetMk S 2 ((i38MonicRear a u).map f)=i38JetMap ϕ 2 i38CubicShortV := by
  let ϕ:=i38CubicMap (f a) hp root
  let G:=i38MonicDiagonal a u 4
  let μ:=i38JetMap ϕ 2
  let m:=i38JetMk S 2
  have cmp : (X:S[X])^5∣G.map f-i38JetPoly ϕ i38CubicTimeDiagonal :=
    i38_actual_monic_residue_gate_comparison f a u live clean cubic hp orientation slope root literal
  refine ⟨?_,?_,?_⟩
  · apply i38_jet_mk_of_coeff
    intro j
    let k : Fin 5:=⟨j.val,lt_trans j.isLt (by decide : 3<5)⟩
    have e:=X_pow_dvd_iff.mp cmp k.val k.isLt
    rw [coeff_sub,coeff_map] at e
    have c:=i38_jet_poly_coeff ϕ i38CubicTimeDiagonal k
    have h : f (G.coeff k.val)=(i38JetPoly ϕ i38CubicTimeDiagonal).coeff k.val := sub_eq_zero.mp e
    change f (G.coeff k.val)=_
    rw [h,c]
    simp only [i38CubicTimeDiagonal,i38CubicShortG,i38CubicTimeData,coeff_ofCoeffs]
    rfl
  · rw [map_C,orientation]
    simp only [map_ofNat]
  · have d : ϕ i38CubicD=f (i38MonicScale a u) :=
      i38_cubic_map_D f a u live clean cubic hp orientation root
    have v : (i38MonicRear a u).map f=C (1:S)+C ((f (i38MonicScale a u))^2)*X := by
      simp [i38MonicRear]
    have dc : μ (constant (i38CubicD^2))=m (C ((ϕ i38CubicD)^2)) := by
      change i38JetMap ϕ 2 (constant (i38CubicD^2))=_
      rw [i38JetMap,i38_jet_lift_const,RingHom.comp_apply,RingHom.comp_apply,map_pow]
    have mc : μ generator=m X := by
      change i38JetMap ϕ 2 generator=_
      rw [i38JetMap,i38_jet_lift_gen]
    change m ((i38MonicRear a u).map f)=μ i38CubicShortV
    rw [i38CubicShortV,map_add,map_one,map_mul,dc,mc,v,←d]
    simp only [map_add,map_mul,C_1,map_one]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
