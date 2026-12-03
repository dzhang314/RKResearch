module

public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Unit0
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Unit1
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Unit2
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Unit3
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Unit4
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Unit5
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Unit6
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Unit7
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Unit8
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Unit9
public import RKCert.ReviewedNative.SDIRK8NineOriginalSampleTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

open OriginalMarkFit MarkedQuadrature MarkedQuadrature.NineFit SixAffineProducts
variable {K : Type*} [Field K] [CharZero K] {g y z : K}

theorem bezout_samples (p : Section pencilTwelve1 law yr g y z) (i : Fin 10) :
    powerAt (fun j=>val (bez0 j) g z) (i.val:K)*powerAt (fun j=>val (quint0 j) g z) (i.val:K)+
      powerAt (fun j=>val (bez1 j) g z) (i.val:K)*powerAt (fun j=>val (quint1 j) g z) (i.val:K)=1:=by
  have row (j : Fin 10) : val (twoProducts law bez0 bez1 quint0 quint1 (j.val:ℤ)) g z=val (castP [1]) g z:=by
    fin_cases j
    · exact reflect_eq _ _ _ g z p.base unit_0
    · exact reflect_eq _ _ _ g z p.base unit_1
    · exact reflect_eq _ _ _ g z p.base unit_2
    · exact reflect_eq _ _ _ g z p.base unit_3
    · exact reflect_eq _ _ _ g z p.base unit_4
    · exact reflect_eq _ _ _ g z p.base unit_5
    · exact reflect_eq _ _ _ g z p.base unit_6
    · exact reflect_eq _ _ _ g z p.base unit_7
    · exact reflect_eq _ _ _ g z p.base unit_8
    · exact reflect_eq _ _ _ g z p.base unit_9
  simpa only [Int.cast_natCast] using original_unit_sample p.quadratic bez0 bez1 quint0 quint1 (i.val:ℤ) (row i)

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
