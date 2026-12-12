module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueRawQAtModel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ShiftedFrontPair

@[expose] public section

/-! Read the needed shifted q coefficients of the true path.
The rear q is read at constant order only. No q3 coefficient
or equality of two paths beyond the checked window occurs. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter1Sparse (centerOneRawReducedQ)
open VerticalCenter2Model (rawGate)

local instance : Fact (1<1031) := ⟨by decide⟩

variable {R S : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S]

noncomputable def i38CubicTimeRawQ : Fin 4→I38CubicTime 4 :=
  centerOneRawReducedQ i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear

theorem i38_monic_residue_q012_coeff (f : R→+*S) (a u : R) (live : f a≠0)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (hp : (1031:S)=0) (orientation : f u=559)
    (slope : IsUnit (i38MonicScale a u)) (root : centerOneCubic (559:S) (f a)=0)
    (literal : rawGate i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear=0)
    (q₀ q₁ : I38CubicTime 2) (q₂ : I38ResidueCubic)
    (fit₀ : ∀j : Fin 3,MonicCoefficientModel.coeff (i38CubicTimeRawQ 0)
      ⟨j.val+2,by have h:=j.isLt; omega⟩=MonicCoefficientModel.coeff q₀ j)
    (fit₁ : ∀j : Fin 3,MonicCoefficientModel.coeff (i38CubicTimeRawQ 1)
      ⟨j.val+2,by have h:=j.isLt; omega⟩=MonicCoefficientModel.coeff q₁ j)
    (fit₂ : MonicCoefficientModel.coeff (i38CubicTimeRawQ 2) (2:Fin 5)=q₂) :
    let ϕ:=i38CubicMap (f a) hp root
    let Q:=i38StrippedQPath (i38MonicDiagonal a u 4) (C u) (i38MonicRear a u)
    (∀j : Fin 3,f ((Q 0).coeff j.val)=ϕ (MonicCoefficientModel.coeff q₀ j)) ∧
      (∀j : Fin 3,f ((Q 1).coeff j.val)=ϕ (MonicCoefficientModel.coeff q₁ j)) ∧
      f ((Q 2).coeff 0)=ϕ q₂ := by
  let ϕ:=i38CubicMap (f a) hp root
  let p:=centerOneRawReducedQ (i38MonicDiagonal a u 4) (C u) (i38MonicRear a u)
  let Q:=i38StrippedQPath (i38MonicDiagonal a u 4) (C u) (i38MonicRear a u)
  have read (i : Fin 4) (j : Fin 3) :
      f ((Q i).coeff j.val)=ϕ (MonicCoefficientModel.coeff (i38CubicTimeRawQ i)
        ⟨j.val+2,by have h:=j.isLt; omega⟩) := by
    let k : Fin 5:=⟨j.val+2,by have h:=j.isLt; omega⟩
    have e:=i38_monic_residue_raw_q_at_mk f a u live clean cubic hp orientation slope root literal i
    change i38JetMk S 4 ((p i).map f)=i38JetMap ϕ 4 (i38CubicTimeRawQ i) at e
    have c:=i38_jet_map_coeff ϕ 4 ((p i).map f) (i38CubicTimeRawQ i) e k
    rw [coeff_map] at c
    change f ((p i).divX.divX.coeff j.val)=_
    rw [coeff_divX,coeff_divX]
    exact c
  refine ⟨?_,?_,?_⟩
  · intro j
    exact (read 0 j).trans (congrArg ϕ (fit₀ j))
  · intro j
    exact (read 1 j).trans (congrArg ϕ (fit₁ j))
  · exact (read 2 0).trans (congrArg ϕ fit₂)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
