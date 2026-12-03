module

public import RKCert.ReviewedNative.SDIRK8BlindDonorGridDegree
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.DonorGrid
open FiveCardinal PolynomialFunctionGrid
variable {K : Type*} [Field K]

def fixedBase (w : ℕ→K) (X Z : K) (i : Site) (k : ℕ) := marks w k (outside X Z i)
def donorBase (w : ℕ→K) (X Z : K) (k : ℕ) := marks w k [0,X,Z]

theorem donor_from_base (w : ℕ→K) (X Z v : K) :
    donorRead w X Z v=donorBase w X Z 1-v*donorBase w X Z 0 := by
  simp only [donorRead,donorBase,marks,Nat.reduceAdd]
  ring

def openingL (L : ProductFile K) (g x y t : K) :=
  fixedRead (VR g x) (Xrear g y) (Zrear g y) t (2-t) .zero+
    lambda (Wread g x) (VR g x) (Xrear g y) (Zrear g y) t (2-t) (L.ratio .first)
def openingR (L : ProductFile K) (g x y t : K) :=
  L.ratio .zero*fixedRead (Wread g x) (Xrear g y) (Zrear g y) t (2-t) .zero

theorem opening_all [CharZero K] (L : ProductFile K) (g x y : K)
    (h : ∀ i : Fin 3,openingL L g x y (i.val:K)=openingR L g x y (i.val:K)) :
    ∀ t, openingL L g x y t=openingR L g x y t := by
  exact grid ((fixed _ _ _ .zero).add (lam _ _ _ _ _))
    ((constant (L.ratio .zero)).mul (fixed _ _ _ .zero)) h

theorem raw_all [CharZero K] (L : ProductFile K) (g x y : K) (a : ℕ→K)
    (h : ∀ i : Fin 7,rawCheck L g x y (i.val:K)=SexticDonorBezout.sextic a (i.val:K)) :
    ∀ t,rawCheck L g x y t=SexticDonorBezout.sextic a t :=
  grid (actual L g x y) (sextic a) h

theorem reflected_all [CharZero K] (a b : ℕ→K)
    (h : ∀ i : Fin 7,SexticDonorBezout.sextic a (2-(i.val:K))=SexticDonorBezout.sextic b (i.val:K)) :
    ∀ t,SexticDonorBezout.sextic a (2-t)=SexticDonorBezout.sextic b t := by
  have eq : Fits 6 (fun t=>SexticDonorBezout.sextic a (2-t)):=by
    simpa only [neg_one_mul,sub_eq_add_neg] using (sextic a).comp_affine 2 (-1)
  exact grid eq (sextic b) h

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.DonorGrid
