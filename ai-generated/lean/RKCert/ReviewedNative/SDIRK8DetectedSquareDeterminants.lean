module

public import RKCert.ReviewedNative.GradedFiveCoordinateDeterminant
public import RKCert.ReviewedNative.GradedSignedVolterraRows
public import RKCert.ReviewedNative.SDIRK8SignedQuadraticTransfer
public import RKCert.ReviewedNative.GradedForwardQuarticColumn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! The genuine physical five-by-five square obstruction in each orientation.
The signed version uses the original output weights and is asserted only for
a detected ordinary defect. It does not postulate squaring signed vectors. -/
namespace RKResearch.Certified.Graded.FiveCoordinate
open CubicReads RearRead
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

omit [CharZero K] in
theorem ordinary_square (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (nz : ∀ i,A i i≠0) (site : Fin 5→Fin s) (scale : Fin 5→K)
    (U : Fin 4→Fin s→K) (paid : ∀k,U k∈treeSpace A 2) :
    (sample site scale (appendColumn (fun k=>volterra A (U k)) ((D2 A)^2))).det=0:=by
  have law:=quartic_image_of_ten o w lo nz
  have pure : D2 A∈zeroSpace A 2:=monomialStageDefect_mem A 1
  apply det_zero_augmented (zeroSpace A 4) law.2.2.le site scale
  · intro k
    exact volterra_treeSpace o 2 (by decide) (paid k)
  · simpa only [pow_two] using zeroSpace_mul pure pure

def signedMatrix (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (site : Fin 5→Fin s)
    (U : Fin 4→Fin s→K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of (fun i j=>Fin.lastCases ((signedSecond A b (site i)/b (site i))^2)
    (fun k=>reverseVolterra A (U k) (site i)/b (site i)) j)

theorem detected_square (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) {z : Fin s} (sink : Sink A z) (live : b*D2 A≠0)
    (site : Fin 5→Fin s) (U : Fin 4→Fin s→K) (paid : ∀k,cleanTest A 5 (U k)) :
    (signedMatrix A b site U).det=0:=by
  obtain ⟨a,fit⟩:=weighted_quadratic_line o w lo ng hd sink
  have na : a≠0:=by
    intro az
    apply live
    funext i
    simpa only [az,zero_mul,Pi.zero_apply,Pi.mul_apply] using fit i
  let q:=a⁻¹ • D2 A
  have hq : q∈zeroSpace A 2:=(zeroSpace A 2).smul_mem _ (monomialStageDefect_mem A 1)
  have signed (i : Fin s) : signedSecond A b i=b i*q i:=by
    change _=b i*(a⁻¹*D2 A i)
    rw [mul_left_comm,fit i,←mul_assoc,inv_mul_cancel₀ na,one_mul]
  have zero:=det_zero_augmented (silentRows A 3)
    (rank_eight_silent o w lo (fun i=>(hd i).trans_ne ng)).2.2.2 site (fun i=>(b (site i))⁻¹)
    (fun k=>reverseVolterra A (U k)) (fun i=>b i*(q i*q i))
    (fun k=>clean_volterra o (by decide : 3+2≤8) (paid k))
    (weighted_silent o (by decide : 4+3+1≤8) (zeroSpace_mul hq hq))
  refine (congrArg Matrix.det ?_).trans zero
  ext i j
  refine Fin.lastCases ?_ (fun k=>?_) j
  · simp only [signedMatrix,sample,appendColumn,Matrix.of_apply,Fin.lastCases_last,signed]
    by_cases bz : b (site i)=0
    · simp [bz]
    · field_simp
  · simp only [signedMatrix,sample,appendColumn,Matrix.of_apply,Fin.lastCases_castSucc,div_eq_mul_inv]
    exact mul_comm _ _

end RKResearch.Certified.Graded.FiveCoordinate
