module

public import RKCert.ReviewedNative.SDIRK8OriginalFrontClockNorm

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
open IntegerPolyRootReplay DepthEight.MarkedCell SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
variable {R S : Type*} [CommRing R] [CommRing S]

def mapBi (φ : R→+*S) (r : Bi R) : Bi S :=⟨φ r.zz,φ r.xz,φ r.zx,φ r.xx⟩

theorem map_cells (φ : R→+*S) (g u v : R) (M : Fin 3→Fin 3→Cell) (i j : Fin 3) :
    φ (intCells M g u v i j)=intCells M (φ g) (φ u) (φ v) i j := by
  have h (f : Cell) : φ (value f g u v)=value f (φ g) (φ u) (φ v) := by
    simp only [value,panel,map_add,map_mul,Kronecker.map_horner φ]
  by_cases hc : i=1 <;> simp only [intCells,reflected,hc,ite_true,ite_false,map_sub,h]

theorem map_strict (φ : R→+*S) (P : NineCells R) :
    mapBi φ (strictForm P)=strictForm (fun i j=>φ (P i j)) := by
  simp only [mapBi,strictForm,corners,detTwo,shifted,map_mul,map_sub,map_add,map_one,map_zero]

theorem map_mixed (φ : R→+*S) (P T : NineCells R) :
    mapBi φ (mixedForm P T)=mixedForm (fun i j=>φ (P i j)) (fun i j=>φ (T i j)) := by
  simp only [mapBi,mixedForm,corners,polar,shifted,map_mul,map_sub,map_add,map_one,map_zero]

theorem map_rows (φ : R→+*S) (g u v : R) (j : Fin 3) :
    mapBi φ (integralRows g u v j)=integralRows (φ g) (φ u) (φ v) j := by
  fin_cases j
  · exact (map_strict φ _).trans (congrArg strictForm (funext fun i=>funext fun j=>map_cells φ g u v cellsStrict i j))
  · exact (map_mixed φ _ _).trans (congrArg₂ mixedForm (funext fun i=>funext fun j=>map_cells φ g u v cellsMass i j)
      (funext fun i=>funext fun j=>map_cells φ g u v cellsStrict i j))
  · exact (map_mixed φ _ _).trans (congrArg₂ mixedForm (funext fun i=>funext fun j=>map_cells φ g u v cellsClock i j)
      (funext fun i=>funext fun j=>map_cells φ g u v cellsStrict i j))

theorem map_norm (φ : R→+*S) (g u v : R) :
    φ (Legendre.FullFourth.norm g u v)=Legendre.FullFourth.norm (φ g) (φ u) (φ v) := by
  simp only [Legendre.FullFourth.norm,QuadraticClockNorm.map_norm,Legendre.FullFourth.raw_map,
    ←map_rows φ g u v 0,←map_rows φ g u v 1,mapBi,constant,linear,square,map_pow,map_mul,map_sub,map_add]

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
