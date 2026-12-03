module

public import RKCert.ReviewedNative.SDIRK8SignedFiveMass00
public import RKCert.ReviewedNative.SDIRK8SignedFiveMass01
public import RKCert.ReviewedNative.SDIRK8SignedFiveMass02
public import RKCert.ReviewedNative.SDIRK8SignedFiveMass03
public import RKCert.ReviewedNative.SDIRK8SignedFiveMass04
public import RKCert.ReviewedNative.SDIRK8SignedFiveMass05
public import RKCert.ReviewedNative.SDIRK8SignedFiveMass06
public import RKCert.ReviewedNative.SDIRK8SignedFiveMass07
public import RKCert.ReviewedNative.SDIRK8SignedFiveMass08
public import RKCert.ReviewedNative.SDIRK8SignedFiveMass09
public import RKCert.ReviewedNative.SDIRK8SignedFiveMass10
public import RKCert.ReviewedNative.SDIRK8SignedFiveMass11
public import RKCert.ReviewedNative.SDIRK8OneTwoSixRows

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay FiveSiteCardinal GradedPathHeight GradedPathHeight.Profile ShiftedWords
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

def x (g : K) (i : Fin 5) := 1-y g i
def mFit (g B : K) (i : Fin 5) := (biasMass i).value g+B*(slopeMass i).value g

theorem actual_mass_pencil (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {z u v k l : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (one : (forwardProfile short).PairAt 1 u v) (dOne : nodes A u≠nodes A v)
    (two : (forwardProfile short).PairAt 2 k l) (dTwo : nodes A k≠nodes A l)
    (tail : Fin 5→Fin (s+1)) (sing : ∀ j,(forwardProfile short).Alone (7-j.val) (tail j)) :
    nodes A k+nodes A l=sumA.value g ∧
    ∀ i,b (tail i)*earlyQuartic g (sumA.value g) (nodes A k*nodes A l) (x g i)=
      mFit g (nodes A k*nodes A l) i := by
  obtain ⟨rt,sites,_,_⟩:=true_five_local_bank o w low nz hd tail sing
  have X : (fun i=>nodes A (tail i))=x g:=by
    funext i
    dsimp only [x]
    linear_combination -(sites i)
  have inj : Function.Injective (x g):=by
    intro i j e
    apply distinct_sites g rt
    change 1-y g i=1-y g j at e
    linear_combination -e
  let a:=nodes A k+nodes A l
  let B:=nodes A k*nodes A l
  let m:=fun i=>b (tail i)*earlyQuartic g a B (x g i)
  obtain ⟨mom,signed⟩:=first_two_six_rows o w low nz hd short src one dOne two dTwo tail sing
  have site (i) : nodes A (tail i)=x g i:=congrFun X i
  change ∀ j,j≤3→moment (fun i=>b (tail i)*earlyQuartic g a B (nodes A (tail i)))
    (fun i=>nodes A (tail i)) j=ClockPolynomialMoments.integral (quarticCoeffs g a B) j at mom
  change ∀ j,j≤1→moment (fun i=>b (tail i)*earlyQuartic g a B (nodes A (tail i))*ratio g i)
    (fun i=>nodes A (tail i)) j=0 at signed
  simp only [site] at mom signed
  have cfit (i : Fin 5) : cubicValue (fun j=>(sumPoly j).value g) (x g i)=
      ratio g i*(rLin0.value g+rLin1.value g*x g i):=by
    fin_cases i
    · exact cub0 g rt
    · exact cub1 g rt
    · exact cub2 g rt
    · exact cub3 g rt
    · exact cub4 g rt
  have mfit (i : Fin 5) : (x g i)^4+cubicValue (fun j=>(monicPoly j).value g) (x g i)=monoScale.value g*ratio g i:=by
    fin_cases i
    · exact monic0 g rt
    · exact monic1 g rt
    · exact monic2 g rt
    · exact monic3 g rt
    · exact monic4 g rt
  have sumEq : a=sumA.value g:=recover_sum (m:=m) cfit (cal0 g rt) (cal1 g rt) (cal2 g rt) mom signed
  have a0 (j : ℕ) (lim : j≤3) : moment (fun i=>(biasMass i).value g) (x g) j=
      J g (j+2)-a*J g (j+1):=by
    rw [sumEq]
    have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3:=by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact basis0 g rt
    · exact basis1 g rt
    · exact basis2 g rt
    · exact basis3 g rt
  have a1 (j : ℕ) (lim : j≤3) : moment (fun i=>(slopeMass i).value g) (x g) j=J g j:=by
    have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3:=by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact slopes0 g rt
    · exact slopes1 g rt
    · exact slopes2 g rt
    · exact slopes3 g rt
  have aff:=recover_masses (m:=m) inj mfit mom (signed 0 (by decide)) a0 (basisZero g rt) a1 (slopesZero g rt)
  refine ⟨sumEq,fun i=>?_⟩
  rw [←sumEq]
  exact congrFun aff i

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
