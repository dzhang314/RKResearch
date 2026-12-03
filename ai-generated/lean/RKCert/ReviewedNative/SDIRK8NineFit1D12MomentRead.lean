module

public import RKCert.ReviewedNative.SDIRK8NineFit1D12PowerRead
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Moment0
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Moment1
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Moment2
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Moment3
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Moment4
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Moment5
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Moment6
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Moment7
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Moment8
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

open MarkedQuadrature MarkedQuadrature.NineFit OriginalMarkFit
variable {K : Type*} [Field K] [CharZero K] {g y z : K}

theorem actual_wZero (p : Section pencilTwelve1 law yr g y z) (k : ℕ) (hk : k≤8) :
    moment (fun i=>val (wZero i) g z) (fun i=>val (sites i) g z) k=(1:K)/((k+1:ℕ):K) := by
  have row (j : Fin 9) : val (massSum 9 (fun i=>prod law (wZero i) (cpow j.val i))) g z=
    (1:K)/((j.val+1:ℕ):K) := by
    fin_cases j
    · exact (reflect_eq _ _ _ g z p.base wZero_moment_0).trans (integral_val 0 g z)
    · exact (reflect_eq _ _ _ g z p.base wZero_moment_1).trans (integral_val 1 g z)
    · exact (reflect_eq _ _ _ g z p.base wZero_moment_2).trans (integral_val 2 g z)
    · exact (reflect_eq _ _ _ g z p.base wZero_moment_3).trans (integral_val 3 g z)
    · exact (reflect_eq _ _ _ g z p.base wZero_moment_4).trans (integral_val 4 g z)
    · exact (reflect_eq _ _ _ g z p.base wZero_moment_5).trans (integral_val 5 g z)
    · exact (reflect_eq _ _ _ g z p.base wZero_moment_6).trans (integral_val 6 g z)
    · exact (reflect_eq _ _ _ g z p.base wZero_moment_7).trans (integral_val 7 g z)
    · exact (reflect_eq _ _ _ g z p.base wZero_moment_8).trans (integral_val 8 g z)
  exact (fixed_moment_val law sites wZero (cpow k) k g z p.quadratic (actual_powers p k (by omega))).symm.trans
    (row ⟨k,by omega⟩)

theorem actual_wSlope (p : Section pencilTwelve1 law yr g y z) (k : ℕ) (hk : k≤8) :
    moment (fun i=>val (wSlope i) g z) (fun i=>val (sites i) g z) k=if k=8 then 1 else 0 := by
  have row (j : Fin 9) : val (massSum 9 (fun i=>prod law (wSlope i) (cpow j.val i))) g z=
    if j.val=8 then 1 else 0 := by
    have zero : val (castP [0]) g z=0:=by simp [castP_val,eval]
    have one : val (castP [1]) g z=1:=by simp [castP_val,eval]
    fin_cases j
    · exact (reflect_eq _ _ _ g z p.base wSlope_moment_0).trans zero
    · exact (reflect_eq _ _ _ g z p.base wSlope_moment_1).trans zero
    · exact (reflect_eq _ _ _ g z p.base wSlope_moment_2).trans zero
    · exact (reflect_eq _ _ _ g z p.base wSlope_moment_3).trans zero
    · exact (reflect_eq _ _ _ g z p.base wSlope_moment_4).trans zero
    · exact (reflect_eq _ _ _ g z p.base wSlope_moment_5).trans zero
    · exact (reflect_eq _ _ _ g z p.base wSlope_moment_6).trans zero
    · exact (reflect_eq _ _ _ g z p.base wSlope_moment_7).trans zero
    · exact (reflect_eq _ _ _ g z p.base wSlope_moment_8).trans one
  exact (fixed_moment_val law sites wSlope (cpow k) k g z p.quadratic (actual_powers p k (by omega))).symm.trans
    (row ⟨k,by omega⟩)

theorem actual_hZero (p : Section pencilTwelve1 law yr g y z) (k : ℕ) (hk : k≤5) :
    moment (fun i=>val (hZero i) g z) (fun i=>val (sites i) g z) k=0 := by
  have row (j : Fin 6) : val (massSum 9 (fun i=>prod law (hZero i) (cpow j.val i))) g z=
    0 := by
    have zero : val (castP [0]) g z=0:=by simp [castP_val,eval]
    fin_cases j
    · exact (reflect_eq _ _ _ g z p.base hZero_moment_0).trans zero
    · exact (reflect_eq _ _ _ g z p.base hZero_moment_1).trans zero
    · exact (reflect_eq _ _ _ g z p.base hZero_moment_2).trans zero
    · exact (reflect_eq _ _ _ g z p.base hZero_moment_3).trans zero
    · exact (reflect_eq _ _ _ g z p.base hZero_moment_4).trans zero
    · exact (reflect_eq _ _ _ g z p.base hZero_moment_5).trans zero
  exact (fixed_moment_val law sites hZero (cpow k) k g z p.quadratic (actual_powers p k (by omega))).symm.trans
    (row ⟨k,by omega⟩)

theorem actual_hSlope (p : Section pencilTwelve1 law yr g y z) (k : ℕ) (hk : k≤5) :
    moment (fun i=>val (hSlope i) g z) (fun i=>val (sites i) g z) k=0 := by
  have row (j : Fin 6) : val (massSum 9 (fun i=>prod law (hSlope i) (cpow j.val i))) g z=
    0 := by
    have zero : val (castP [0]) g z=0:=by simp [castP_val,eval]
    fin_cases j
    · exact (reflect_eq _ _ _ g z p.base hSlope_moment_0).trans zero
    · exact (reflect_eq _ _ _ g z p.base hSlope_moment_1).trans zero
    · exact (reflect_eq _ _ _ g z p.base hSlope_moment_2).trans zero
    · exact (reflect_eq _ _ _ g z p.base hSlope_moment_3).trans zero
    · exact (reflect_eq _ _ _ g z p.base hSlope_moment_4).trans zero
    · exact (reflect_eq _ _ _ g z p.base hSlope_moment_5).trans zero
  exact (fixed_moment_val law sites hSlope (cpow k) k g z p.quadratic (actual_powers p k (by omega))).symm.trans
    (row ⟨k,by omega⟩)


end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
