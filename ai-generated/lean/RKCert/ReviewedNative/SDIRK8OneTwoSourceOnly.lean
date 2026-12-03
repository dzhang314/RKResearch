module

public import RKCert.ReviewedNative.SDIRK8OneTwoForcedDonors
public import RKCert.ReviewedNative.SDIRK8ZeroScaleQuartic
public import RKCert.ReviewedNative.SDIRK8SevenLateNonSource

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open ShiftedWords CubicReads RearRead FrontRead GradedPathHeight GradedPathHeight.Profile

variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

omit [CharZero K] in
theorem single_clean_rows {z : Fin (s+1)} (nz : g≠0) (q : D2 A=g^2 • Pi.single z (1:K)) :
    Pi.single z (1:K)∈zeroSpace A 2 ∧ ∀ w,cleanTest A 2 w → w z=0 := by
  have eq : (g^2)⁻¹ • D2 A=Pi.single z (1:K):=by rw [q,smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 nz),one_smul]
  have m : Pi.single z (1:K)∈zeroSpace A 2:=eq ▸ (zeroSpace A 2).smul_mem _ (monomialStageDefect_mem A 1)
  refine ⟨m,fun w h=>?_⟩
  simpa only [row_apply,dotProduct_single_one] using h _ m

/-- In the true {1,2} layout, the literal source is the only physical
quadratic defect, including the case of a repeated source abscissa at
height two. Its standard coordinate is a paid pure quadratic. -/
theorem first_two_source_only (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {z u v k l : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (one : (forwardProfile short).PairAt 1 u v) (dOne : nodes A u≠nodes A v)
    (two : (forwardProfile short).PairAt 2 k l) (dTwo : nodes A k≠nodes A l)
    (tail : Fin 5→Fin (s+1)) (sing : ∀ j,(forwardProfile short).Alone (7-j.val) (tail j)) :
    D2 A=g^2 • Pi.single z (1:K) ∧ Pi.single z (1:K)∈zeroSpace A 2 ∧ b z=0 ∧
      ∀ w,cleanTest A 2 w → w z=0 := by
  let D:=forwardProfile short
  have all:=cover_full o w low nz hd D
  obtain ⟨law,dz,du,dv,_,_⟩:=first_two_donor_quadratic o w low nz hd short src one dOne two dTwo tail sing
  have idp : ∀ i,D2 A i=0 ∨ D2 A i=g^2:=by
    by_cases hk : shift A g k=0
    · have hl : shift A g l≠0:=by
        intro hl
        apply dTwo
        change nodes A k-g*1=0 at hk
        change nodes A l-g*1=0 at hl
        linear_combination hk-hl
      exact zero_scale_idempotent o w low nz hd law short src one dOne two.right.1 two.right.2 hl
    · exact zero_scale_idempotent o w low nz hd law short src one dOne two.left.1 two.left.2 hk
  have fx:=Seven.suffix_sites o w low nz hd tail sing
  have clean {i : Fin (s+1)} (old : i≠z) : D2 A i=0:=by
    have ai:=all i
    have lim:=D.bound i ai
    by_cases zero : D.level i=0
    · exact False.elim (old (src.2.2 i ai zero))
    by_cases first : D.level i=1
    · rcases one.cover i ai first with hit|hit <;> rw [hit] <;> assumption
    by_cases second : D.level i=2
    · exact zero_scale_second_clean o w low nz hd law short src one dOne ai second (idp i)
    let j : Fin 5:=⟨7-D.level i,by omega⟩
    have place : i=tail j:=(sing j).2.2 _ ai (by change D.level i=7-(7-D.level i);omega)
    apply clean_of_zero_scale law nz
    rw [place]
    intro collision
    have atg : nodes A (tail j)=g:=by
      change nodes A (tail j)-g*1=0 at collision
      linear_combination collision
    exact Seven.no_late_source g fx.1 j ((fx.2 j).symm.trans (congrArg (fun t:K=>(carrierScale:K)*t) atg))
  have source : D2 A=g^2 • Pi.single z (1:K):=by
    funext i
    by_cases eq : i=z
    · subst i
      simpa only [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one] using dz
    · simpa only [Pi.smul_apply,Pi.single_eq_of_ne eq,smul_eq_mul,mul_zero] using clean eq
  obtain ⟨pure,silent⟩:=single_clean_rows nz source
  exact ⟨source,pure,silent b (clean_seed o (by decide)),silent⟩

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
