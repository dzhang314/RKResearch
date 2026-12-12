module

public import RKCert.ReviewedNative.ValuationMonicTimeJetModel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ShiftedFrontPair
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveWordMap

@[expose] public section

/-! The degree-two right pair only sees two front q windows
in the three-slot model. The input polynomial and model may
live in different rings, with exact coefficient maps to the
same target. Neither q2 nor q3 is read by this pair. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut MonicCoefficientModel ArchiveQ0.ExteriorPencil

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]

theorem i38_historical_pairs_map (f : R→+*S) (g u v : R) (Q : Fin 4→R) (i : Fin 6) :
    archiveMapPair f (historicalSixPairs g u v Q i)=
      historicalSixPairs (f g) (f u) (f v) (fun k=>f (Q k)) i := by
  simp only [historical_six_pairs_read]
  exact archive_deck_map f g u v Q i

theorem i38_historical_middle_map (f : R→+*S) (g u v : R) (Q : Fin 4→R) (front : Bool) :
    archiveMapPair f (historicalMiddlePair g u v Q front)=
      historicalMiddlePair (f g) (f u) (f v) (fun k=>f (Q k)) front := by
  cases front
  · exact i38_historical_pairs_map f g u v Q 4
  · exact i38_historical_pairs_map f g u v Q 3

theorem i38_middle_true_first_three (g u v : R) (Q S : Fin 4→R)
    (a : Q 0=S 0) (b : Q 1=S 1) (c : Q 2=S 2) :
    historicalMiddlePair g u v Q true=historicalMiddlePair g u v S true := by
  simp only [historicalMiddlePair,if_pos rfl,historicalTable,pairTable,historicalForms,a,b,c]

theorem i38_read_fourth_pair_of_low_model [Nontrivial A]
    (f : R→+*S) (ϕ : A→+*S) (G U V : R[X]) (Q : Fin 4→R[X])
    (g u v q₀ q₁ : I38JetModel A 2)
    (fg : i38JetMk S 2 (G.map f)=i38JetMap ϕ 2 g)
    (fu : i38JetMk S 2 (U.map f)=i38JetMap ϕ 2 u)
    (fv : i38JetMk S 2 (V.map f)=i38JetMap ϕ 2 v)
    (fq₀ : i38JetMk S 2 ((Q 0).map f)=i38JetMap ϕ 2 q₀)
    (fq₁ : i38JetMk S 2 ((Q 1).map f)=i38JetMap ϕ 2 q₁) :
    let p:=historicalSixPairs G U V Q 4
    let b:=historicalMiddlePair g u v ![q₀,q₁,0,0] false
    f (p.x.coeff 2)=ϕ (MonicCoefficientModel.coeff b.x (2:Fin 3)) ∧
      f (p.z.coeff 2)=ϕ (MonicCoefficientModel.coeff b.z (2:Fin 3)) := by
  let μ:=i38JetMap ϕ 2
  let F:=(i38JetMk S 2).comp (mapRingHom f)
  let t : Fin 4→I38JetModel A 2:=![q₀,q₁,0,0]
  let p:=historicalSixPairs G U V Q 4
  let b:=historicalMiddlePair g u v t false
  have eq:=i38_historical_pairs_map F G U V Q 4
  change archiveMapPair F p=historicalMiddlePair (F G) (F U) (F V) (fun j=>F (Q j)) false at eq
  have Gf : F G=μ g := fg
  have Uf : F U=μ u := fu
  have Vf : F V=μ v := fv
  have Qf₀ : F (Q 0)=μ (t 0) := fq₀
  have Qf₁ : F (Q 1)=μ (t 1) := fq₁
  have Qf:=i38_middle_false_front_only (μ g) (μ u) (μ v)
    (fun j=>F (Q j)) (fun j=>μ (t j)) Qf₀ Qf₁
  rw [Gf,Uf,Vf,Qf,←i38_historical_middle_map μ] at eq
  have x : i38JetMk S 2 (p.x.map f)=i38JetMap ϕ 2 b.x := congrArg Pair.x eq
  have z : i38JetMk S 2 (p.z.map f)=i38JetMap ϕ 2 b.z := congrArg Pair.z eq
  have ex:=i38_jet_map_coeff ϕ 2 (p.x.map f) b.x x (2:Fin 3)
  have ez:=i38_jet_map_coeff ϕ 2 (p.z.map f) b.z z (2:Fin 3)
  rw [coeff_map] at ex ez
  exact ⟨ex,ez⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
