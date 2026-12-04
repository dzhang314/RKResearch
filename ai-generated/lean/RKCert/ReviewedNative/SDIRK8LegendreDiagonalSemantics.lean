module

public import RKCert.ReviewedNative.SDIRK8LegendreDiagonalExpressions
public import RKCert.ReviewedNative.SDIRK8OriginalLegendreCofactor

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Expressions
open IntegerPolyRootReplay IntegerPolyRootReplay.DiagonalGrid Interpolation MidpointFour
open SmallProjectiveCubicCut DelayedRatio
variable {K : Type*} [Field K]

theorem lit_value {R : Type*} [CommRing R] (g u v : R) (z : ℤ) :
    DiagonalGrid.read g u v (lit z)=(z:R) := by simp [lit,DiagonalGrid.read,eval]

theorem diagonal_value {R : Type*} [CommRing R] (g u v : R) :
    DiagonalGrid.read g u v diagonal=g := by simp [diagonal,DiagonalGrid.read,eval]

theorem power_value {R : Type*} [CommRing R] (g u v : R) (x : F) (k : ℕ) :
    DiagonalGrid.read g u v (powF x k)=(DiagonalGrid.read g u v x)^k := by
  induction k with
  | zero=>simp [powF,lit_value]
  | succ k ih=>simp only [powF,DiagonalGrid.read,ih,pow_succ]

theorem beta_value (g u v : K) (x : F) :
    DiagonalGrid.read g u v (betaF x)=beta (DiagonalGrid.read g u v x) := by
  simp only [betaF,DiagonalGrid.read,power_value,lit_value,Int.cast_one,Int.cast_ofNat,beta]

theorem feed_value (g u v : K) (x : F) :
    DiagonalGrid.read g u v (feedF x)=feed (DiagonalGrid.read g u v x) := by
  simp only [feedF,DiagonalGrid.read,beta_value,lit_value,Int.cast_ofNat,feed]

theorem cubic_value (g u v : K) (x : F) :
    DiagonalGrid.read g u v (cubicF x)=Opening.cubic (DiagonalGrid.read g u v x) := by
  simp only [cubicF,DiagonalGrid.read,power_value,lit_value,Int.cast_ofNat,Opening.cubic]

theorem num_value (g u v : K) (x : F) :
    DiagonalGrid.read g u v (numeratorF x)=thirdNumerator (DiagonalGrid.read g u v x) := by
  simp only [numeratorF,thirdNumerator,DiagonalGrid.read,beta_value,cubic_value,lit_value,Int.cast_zero,zero_sub]

theorem common_value (g u v : K) (x : F) :
    DiagonalGrid.read g u v (commonF x)=common (DiagonalGrid.read g u v x) := by
  simp only [commonF,common,DiagonalGrid.read,feed_value,beta_value,num_value]

theorem mass_value (g u v : K) (a x : F) :
    DiagonalGrid.read g u v (massF a x)=mass (DiagonalGrid.read g u v a) (DiagonalGrid.read g u v x) := by
  simp only [massF,mass,DiagonalGrid.read,power_value,common_value,lit_value,Int.cast_ofNat]

theorem gauss_value (g u v : K) (x : F) :
    DiagonalGrid.read g u v (gaussF x)=gauss (DiagonalGrid.read g u v x) := by
  simp only [gaussF,gauss,DiagonalGrid.read,power_value,lit_value,Int.cast_one,Int.cast_ofNat]

theorem ranges_value (g u v : K) (a x : F) (i : Fin 3) :
    DiagonalGrid.read g u v (ranges a x i)=
      point false (DiagonalGrid.read g u v a) (DiagonalGrid.read g u v a*DiagonalGrid.read g u v x) i := by
  fin_cases i <;> simp [ranges,DiagonalGrid.read,point,side,lit_value]

theorem weights_value (g u v : K) (x : F) (i : Fin 3) :
    DiagonalGrid.read g u v (weightsF x i)=multipliers (DiagonalGrid.read g u v x) i := by
  fin_cases i <;> simp [weightsF,multipliers,DiagonalGrid.read,power_value,beta_value,num_value,common_value,feed_value]

theorem samples_value (g u v : K) (a x : F) (i : Fin 3) :
    DiagonalGrid.read g u v (samplesF a x i)=samples (DiagonalGrid.read g u v a) (DiagonalGrid.read g u v x) i := by
  simp only [samplesF,samples,DiagonalGrid.read,weights_value,gauss_value,ranges_value]

theorem defects_value (g u v : K) (x : F) (i : Fin 3) :
    DiagonalGrid.read g u v (defectsF x i)=defectSamples (DiagonalGrid.read g u v x) i := by
  fin_cases i <;> simp [defectsF,defectSamples,DiagonalGrid.read,power_value,beta_value,num_value,common_value]

theorem quad_value (g u v : K) (rev : Bool) (a h : F) (z : Fin 3→F) (j : Fin 3) :
    DiagonalGrid.read g u v (quadF rev a h z j)=
      quadratic rev (DiagonalGrid.read g u v a) (DiagonalGrid.read g u v h)
        (fun i=>DiagonalGrid.read g u v (z i)) j := by
  fin_cases j <;> cases rev <;> simp [quadF,quadratic,DiagonalGrid.read,power_value,lit_value]

theorem p_value (g u v : K) (rev : Bool) (a x : F) (i : Fin 3) :
    DiagonalGrid.read g u v (pF rev a x i)=coefP rev (DiagonalGrid.read g u v a) (DiagonalGrid.read g u v x) i := by
  simp only [pF,coefP,quad_value,DiagonalGrid.read,samples_value]

theorem d_value (g u v : K) (rev : Bool) (a x : F) (i : Fin 3) :
    DiagonalGrid.read g u v (dF rev a x i)=coefD rev (DiagonalGrid.read g u v a) (DiagonalGrid.read g u v x) i := by
  simp only [dF,coefD,quad_value,DiagonalGrid.read,defects_value]

end RKResearch.Certified.Graded.DepthNine.Legendre.Expressions
