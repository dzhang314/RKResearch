module

public import RKCert.ReviewedNative.PolynomialFunctionGrid
public import RKCert.ReviewedNative.SexticDonorBezout
public import RKCert.ReviewedNative.SDIRK8BlindProductFile

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.DonorGrid
open FiveCardinal PolynomialFunctionGrid
variable {K : Type*} [Field K]

theorem complement : Fits 1 (fun t : K=>2-t) := (constant 2).sub argument

theorem fixed (w : ℕ→K) (X Z : K) (i : Site) :
    Fits 2 (fun t=>fixedRead w X Z t (2-t) i) := by
  exact ((constant _).sub (complement.mul (constant _))).sub
    (argument.mul ((constant _).sub (complement.mul (constant _))))

private theorem tail (w : ℕ→K) (k : ℕ) (s : List K) :
    Fits 1 (fun t=>marks w k (s++[2-t])) := by
  induction s generalizing k with
  | nil=>exact (constant _).sub (complement.mul (constant _))
  | cons a s ih=>exact (ih (k+1)).sub ((constant a).mul (ih k))

theorem donor (w : ℕ→K) (X Z : K) : Fits 1 (fun t=>donorRead w X Z (2-t)) :=
  tail w 0 [0,X,Z]

theorem lam (w v : ℕ→K) (X Z s : K) :
    Fits 2 (fun t=>lambda w v X Z t (2-t) s) :=
  ((constant s).mul (fixed w X Z .first)).sub (fixed v X Z .first)

theorem three (X Z : K) : Fits 3 (fun t=>F X Z t) :=
  (argument.mul (argument.sub (constant X))).mul (argument.sub (constant Z))

theorem two (X Z : K) (i : Site) : Fits 2 (fun t=>Fi X Z i t) := by
  cases i <;> exact (argument.sub (constant _)).mul ((argument.sub (constant _)).mul (constant 1))

theorem correction (w : ℕ→K) (X Z : K) (c inv : Site→K) (i : Site) :
    Fits 4 (fun t=>corr w X Z t (2-t) c inv i) :=
  (((constant (c i)).mul (two X Z i)).mul (fixed w X Z i)).mul (constant _)

theorem squareBank (w : ℕ→K) (K0 K1 X Z : K) (c inv : Site→K) :
    Fits 4 (fun t=>H w K0 K1 X Z t (2-t) c inv) :=
  ((((three X Z).mul ((constant K1).sub (complement.mul (constant K0)))).add
    (correction w X Z c inv .zero)).add (correction w X Z c inv .first)).add (correction w X Z c inv .second)

theorem markBank (g x : K) : Fits 4 (fun t=>donorU g x t) := by
  let h : K→K:=fun t=>(1-g-g*t-g)/g
  have hh : Fits 1 h:=by
    have r : Fits 1 (fun t=>(1-g-g*t-g)*g⁻¹):=
      (((constant (1-g)).sub ((constant g).mul argument)).sub (constant g)).mul (constant g⁻¹)
    simpa only [h,div_eq_mul_inv] using r
  exact ((((hh.square).sub ((constant 2).mul hh)).sub (constant 1)).mul
    (hh.sub (constant ((x-g)/g)))).mul (hh.sub (constant ((zThree g x-g)/g)))

theorem actual (L : ProductFile K) (g x y : K) :
    Fits 6 (fun t=>rawCheck L g x y t) :=
  ((squareBank _ _ _ _ _ _ _).mul ((donor _ _ _).add (lam _ _ _ _ _))).sub
    ((markBank g x).mul (donor _ _ _).square)

theorem sextic (a : ℕ→K) : Fits 6 (fun t=>SexticDonorBezout.sextic a t) := by
  simp only [SexticDonorBezout.sextic,MomentWindow.eval,mul_zero,add_zero]
  exact (constant _).add (argument.mul ((constant _).add (argument.mul ((constant _).add
    (argument.mul ((constant _).add (argument.mul ((constant _).add (argument.mul
    ((constant _).add (argument.mul (constant _))))))))))))

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.DonorGrid
