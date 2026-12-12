module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentPilot
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResiduePowers567
public import RKCert.ReviewedNative.ValuationWeightedTimeSumCongr

@[expose] public section

/-! A checked scalar weighted moment determines the literal
stock model coefficient. The five-slot row joins these
coefficients without reducing the stock evaluator. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel ArchiveQ0
open scoped BigOperators

local instance : Fact (1<1031) := ⟨by decide⟩

noncomputable def i38CubicTimeBump : I38CubicTime 4 :=
  constant (i38CubicD^2)*generator

noncomputable def i38CubicTimeStockTable (i : Fin 4) (kind : MomentSlot) (rear front : Bool) :
    I38CubicTime 4 :=
  let flag:=i38NormalizedFlags i
  a01PairTable i38CubicTimeDiagonal (historicalWord kind)
    (i38StockLeg i38CubicTimeDiagonal (559:I38CubicTime 4) flag.1)
    (i38StockLeg i38CubicTimeDiagonal (1+i38CubicTimeBump) flag.2.1) rear front

private theorem i38_separated_moment_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A→+*B) (g u y : A) (kind : MomentSlot) (wf wr rear front : Bool) :
    f (i38SeparatedMoment g u y kind wf wr rear front)=
      i38SeparatedMoment (f g) (f u) (f y) kind wf wr rear front := by
  simp only [i38SeparatedMoment,i38MomentAffineRead,map_sum,map_add,map_mul,map_intCast,map_pow]

theorem i38_cubic_time_weighted_moment_read (i : Fin 4) (kind : MomentSlot)
    (rear front : Bool) (j : Fin 5) :
    let z:=i38NormalizedFlags i
    MonicCoefficientModel.coeff (i38SeparatedMoment i38CubicTimeDiagonal
        (559:I38CubicTime 4) i38CubicTimeBump kind z.1 z.2.1 rear front) j=
      i38CubicWeightedMoment i kind rear front j.val := by
  let B:=I38ResidueCubic
  let f : B→+*B:=RingHom.id B
  let m:=i38JetMk B 4
  let μ:=i38JetMap f 4
  let H:=i38JetPoly f i38CubicTimeDiagonal
  let s:=i38CubicD^2
  let z:=i38NormalizedFlags i
  let P:=i38SeparatedMoment H (C (559:B)) (C s*X) kind z.1 z.2.1 rear front
  let p:=i38SeparatedMoment i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeBump
    kind z.1 z.2.1 rear front
  have h : μ i38CubicTimeDiagonal=m H := i38_jet_map_read f 4 i38CubicTimeDiagonal
  have u : μ (559:I38CubicTime 4)=m (C (559:B)) := by simp only [map_ofNat]
  have b : μ i38CubicTimeBump=m (C s*X) := by
    have a : μ (constant s)=m (C s) := by
      change i38JetMap f 4 (constant s)=_
      simp only [i38JetMap,i38_jet_lift_const,RingHom.comp_apply,f,RingHom.id_apply,m]
    have x : μ generator=m (X:B[X]) := by
      change i38JetMap f 4 generator=_
      rw [i38JetMap,i38_jet_lift_gen]
    change μ (constant s*generator)=m (C s*X)
    rw [map_mul,map_mul,a,x]
  have fit : m P=μ p := by
    change m (i38SeparatedMoment H (C (559:B)) (C s*X) kind z.1 z.2.1 rear front)=
      μ (i38SeparatedMoment i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeBump
        kind z.1 z.2.1 rear front)
    rw [i38_separated_moment_map,i38_separated_moment_map,h,u,b]
  have c:=i38_jet_map_coeff f 4 P p fit j
  change P.coeff j.val=MonicCoefficientModel.coeff p j at c
  change MonicCoefficientModel.coeff p j=_
  rw [←c]
  change (i38SeparatedMoment H (C (559:B)) (C s*X) kind z.1 z.2.1 rear front).coeff j.val=_
  rw [i38_separated_moment_coefficient]
  let W (r : Fin 4) (k : Fin 8) :=
    i38MomentAffineRead (559:B) (i38MomentWeightInt kind z.1 z.2.1 rear front r k)
  have slots (k : Fin 8) (n : ℕ) (bound : n≤j.val) :
      (H^k.val).coeff n=i38CubicPowerSlot k n := by
    have lt : n<5 := lt_of_le_of_lt bound j.isLt
    exact i38_cubic_time_power_coeff f k ⟨n,lt⟩
  exact i38_weighted_time_sum_congr s W (fun k n=>(H^k.val).coeff n)
    i38CubicPowerSlot j.val slots

theorem i38_cubic_stock_table_fits (i : Fin 4) (kind : MomentSlot) (rear front : Bool)
    (clean : (559:I38CubicTime 4)^2=1+2*(559:I38CubicTime 4))
    (fit : ∀j : Fin 5,i38CubicWeightedMoment i kind rear front j.val=
      i38CubicMomentTableSlot i kind rear front j.val) :
    i38CubicTimeStockTable i kind rear front=
      i38CubicTimeData 4 (i38CubicMomentTableData i kind rear front) := by
  let z:=i38NormalizedFlags i
  have e:=i38_separated_moment_read i38CubicTimeDiagonal (559:I38CubicTime 4)
    i38CubicTimeBump clean kind z.1 z.2.1 rear front
  change i38SeparatedMoment i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeBump
    kind z.1 z.2.1 rear front=i38CubicTimeStockTable i kind rear front at e
  rw [←e]
  apply Model.eq_fields
  intro j
  have h:=i38_cubic_time_weighted_moment_read i kind rear front j
  change MonicCoefficientModel.coeff (i38SeparatedMoment i38CubicTimeDiagonal
    (559:I38CubicTime 4) i38CubicTimeBump kind z.1 z.2.1 rear front) j=_ at h
  simp only [h,fit j,i38CubicTimeData,coeff_ofCoeffs,i38CubicMomentTableSlot]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
