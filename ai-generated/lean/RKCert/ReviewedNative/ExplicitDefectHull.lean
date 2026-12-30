module
public import RKCert.ReviewedNative.BlockOperatorHull

@[expose] public section
namespace RKResearch.Certified.FilteredStump
open RKResearch FiniteRootedTree FilteredShift TreeStumpMinimal PrescribedTreeStump
open RKCert.LinearFiltration Module SplitCoordinateAlgebra
open scoped Classical Matrix
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- Use the split-coordinate stabilizer directly: a function of any
preserving multiplier is constant on its stabilizer blocks, hence is
itself a preserving multiplier. -/
theorem scalar_function_preserves (c : Fin s→K) (H : Submodule K (Fin s→K))
    (hc : ∀ v∈H,Graded.diag c v∈H) (g : K→K) {v : Fin s→K} (hv : v∈H) :
    (fun i=>g (c i)*v i)∈H := by
  let S := forwardMultiplierStabilizer H
  have hcs : c∈S := hc
  let f : Blocks S→K := Quotient.lift (fun i=>g (c i)) (fun i j h=>congrArg g (h ⟨c,hcs⟩))
  obtain ⟨u,hu⟩ := blockEval_surjective S f
  have he : u.val=fun i=>g (c i) := by
    funext i
    exact congrFun hu (blockOf S i)
  have h : u.val*v∈H := u.property v hv
  rw [he] at h
  exact h

/-- On the nonzero abscissa support, a first-order transport residual
a A v - C v generates the original vector in any common invariant
space. Multiplying the residual by the coordinatewise inverse clock
makes the remaining transport strictly triangular (hence nilpotent). -/
theorem explicit_mem_of_transport_residual (A : Matrix (Fin s) (Fin s) K)
    (ha : ∀ i j,i≤j → A i j=0) (H : Submodule K (Fin s→K))
    (hm : ∀ v∈H,Graded.mat A v∈H)
    (hc : ∀ v∈H,Graded.diag (Graded.nodes A) v∈H)
    (a : K) (v : Fin s→K) (hv : ∀ i,Graded.nodes A i=0→v i=0)
    (hq : a • Graded.mat A v-Graded.diag (Graded.nodes A) v∈H) : v∈H := by
  let c := Graded.nodes A
  let B : Matrix (Fin s) (Fin s) K := fun i j=>a*(c i)⁻¹*A i j
  let T : Module.End K (Fin s→K) := Graded.mat B
  have hT (w : Fin s→K) : T w=(fun i=>(c i)⁻¹*(a • Graded.mat A w) i) := by
    funext i
    change (∑ j, (a*(c i)⁻¹*A i j)*w j)=(c i)⁻¹*(a*(∑ j,A i j*w j))
    rw [←mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hstable (w : Fin s→K) (hw : w∈H) : T w∈H := by
    rw [hT]
    exact scalar_function_preserves _ H hc Inv.inv (H.smul_mem _ (hm w hw))
  have hdiff : T v-v∈H := by
    have h := scalar_function_preserves _ H hc Inv.inv hq
    convert h using 1
    funext i
    rw [hT]
    change (c i)⁻¹*(a • Graded.mat A v) i-v i=
      (c i)⁻¹*((a • Graded.mat A v) i-c i*v i)
    by_cases hi : c i=0
    · simp [hi,hv i hi]
    · rw [mul_sub,←mul_assoc,inv_mul_cancel₀ hi,one_mul]
  have hab : RKCert.StrictLower B := by
    intro i j hij
    rw [show B i j=a*(c i)⁻¹*A i j from rfl,ha i j hij,mul_zero]
  have hnil : T^s=0 := by
    apply LinearMap.ext
    intro w
    funext i
    change ((RKCert.Paired.mat B : Module.End K (Fin s→K))^s) w i=0
    exact RKCert.NearOrder.mat_pow_from hab (v:=w) (k:=0) (by intro j hj;omega) s i (by have:=i.isLt;omega)
  have hpow (n : ℕ) : (T^n) v-v∈H := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
      have h := H.add_mem (hstable _ ih) hdiff
      rw [map_sub] at h
      convert h using 1
      abel
  have h := hpow s
  rw [hnil,LinearMap.zero_apply,zero_sub] at h
  exact H.neg_mem_iff.mp h

/-- Every positive-degree monomial stage defect generates the
abscissa column, not only the C(2) defect. -/
theorem explicit_clock_mem_of_monomial_defect_mem (A : Matrix (Fin s) (Fin s) K)
    (ha : ∀ i j,i≤j → A i j=0) (H : Submodule K (Fin s→K))
    (hm : ∀ v∈H,Graded.mat A v∈H)
    (hc : ∀ v∈H,Graded.diag (Graded.nodes A) v∈H)
    (n : ℕ) (hn : 0<n) (hq : monomialStageDefect A n∈H) : Graded.nodes A∈H := by
  let c := Graded.nodes A
  have hq' : ((n+1:ℕ):K) • Graded.mat A (c^n)-Graded.diag c (c^n)∈H := by
    convert hq using 1
    funext i
    simp [monomialStageDefect,c,pow_succ']
  have hv : c^n∈H := explicit_mem_of_transport_residual A ha H hm hc _ _
    (by intro i hi; simp [c,hi,zero_pow (by omega : n≠0)]) hq'
  have h := scalar_function_preserves c H hc (fun x=> (x^(n-1))⁻¹) hv
  convert h using 1
  funext i
  change c i=(c i^(n-1))⁻¹*c i^n
  by_cases hi : c i=0
  · simp [hi,zero_pow (by omega : n≠0)]
  · have he : c i^n=c i^(n-1)*c i := by
      rw [←pow_succ,show n-1+1=n by omega]
    rw [he,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hi),one_mul]

/-- All positive-degree monomial stage defects generate precisely the
abscissa hull. Their visibility does not depend on distinct clocks or
on a full explicit chain. -/
theorem explicit_monomial_defect_hull_eq_clock_hull (A : Matrix (Fin s) (Fin s) K)
    (ha : ∀ i j,i≤j → A i j=0) {d n : ℕ} (hd : 0<d) (hn : 0<n) :
    operatorHull (boundedDefectOperators A d) (K∙monomialStageDefect A n) =
    operatorHull (boundedDefectOperators A d) (K∙Graded.nodes A) := by
  let G := boundedDefectOperators A d
  let c := Graded.nodes A
  let q := monomialStageDefect A n
  have hclock : Graded.diag c∈G := by
    right
    refine ⟨.leaf ◂ .leaf,?_ ,?_⟩
    · change 2≤d+1
      omega
    · simp [Φ,c]
  have hA : Graded.mat A∈G := Or.inl rfl
  apply le_antisymm
  · apply operatorHull_le_of_invariant G
    · rw [Submodule.span_singleton_le_iff_mem]
      let H := operatorHull G (K∙c)
      have hc : c∈H := le_operatorHull G _ (Submodule.mem_span_singleton_self c)
      have hcv : c^n∈H := by
        have h := scalar_function_preserves c H
          (fun v hv=>operatorHull_invariant G _ hclock hv) (fun x=>x^(n-1)) hc
        convert h using 1
        funext i
        change c i^n=c i^(n-1)*c i
        rw [←pow_succ,show n-1+1=n by omega]
      have hq : ((n+1:ℕ):K) • Graded.mat A (c^n)-Graded.diag c (c^n)∈H :=
        H.sub_mem (H.smul_mem _ (operatorHull_invariant G _ hA hcv))
          (operatorHull_invariant G _ hclock hcv)
      convert hq using 1
      funext i
      simp [monomialStageDefect,c,pow_succ']
    · exact fun E he=>operatorHull_invariant G _ he
  · apply operatorHull_le_of_invariant G
    · rw [Submodule.span_singleton_le_iff_mem]
      change c∈operatorHull G (K∙q)
      exact explicit_clock_mem_of_monomial_defect_mem A ha (operatorHull G (K∙q))
        (fun v hv=>operatorHull_invariant G _ hA hv) (fun v hv=>operatorHull_invariant G _ hclock hv)
        n hn (le_operatorHull G _ (Submodule.mem_span_singleton_self q))
    · exact fun E he=>operatorHull_invariant G _ he

/-- The ordinary C(2) defect is the first instance of the same result. -/
theorem explicit_c2_hull_eq_clock_hull (A : Matrix (Fin s) (Fin s) K)
    (ha : ∀ i j,i≤j → A i j=0) {d : ℕ} (hd : 0<d) :
    operatorHull (boundedDefectOperators A d)
      (K∙((2:K) • Graded.mat A (Graded.nodes A)-(Graded.nodes A)^2)) =
    operatorHull (boundedDefectOperators A d) (K∙Graded.nodes A) := by
  have he : monomialStageDefect A 1=(2:K) • Graded.mat A (Graded.nodes A)-(Graded.nodes A)^2 := by
    funext i
    simp [monomialStageDefect]
  rw [←he]
  exact explicit_monomial_defect_hull_eq_clock_hull A ha hd (by decide)

/-- In particular, a defect flag of grade at least two has an observable
hull in every order-two explicit method. The empty stump already
detects its abscissa column. -/
theorem explicit_defect_hull_not_orthogonal
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {p j k d : ℕ}
    (ho : HasOrder p A b) (hp : 2≤p) (hj : 2≤j) (hd : 0<d)
    (ha : ∀ i l,i≤l → A i l=0) :
    ¬ operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)≤
      (operatorHull (boundedStumpOperators (Graded.mat A) d)
        (stumpSpace (Graded.mat A) (Graded.row b) k)).dualCoannihilator := by
  let G := boundedDefectOperators A d
  let U := Graded.zeroSpace A j
  let W := stumpSpace (Graded.mat A) (Graded.row b) k
  have hq := c2_mem_homogeneousDefects A
  rw [homogeneousDefects_matrix_eq] at hq
  have hU : K∙((2:K) • Graded.mat A (Graded.nodes A)-(Graded.nodes A)^2)≤U :=
    by rw [Submodule.span_singleton_le_iff_mem]; exact Graded.zeroSpace_mono A hj hq
  have hh : operatorHull G
      (K∙((2:K) • Graded.mat A (Graded.nodes A)-(Graded.nodes A)^2))≤operatorHull G U :=
    operatorHull_le_of_invariant G (hU.trans (le_operatorHull G U))
      (fun E he=>operatorHull_invariant G U he)
  rw [explicit_c2_hull_eq_clock_hull A ha hd] at hh
  have hc := hh (le_operatorHull G _ (Submodule.mem_span_singleton_self (Graded.nodes A)))
  have hb : Graded.row b∈W :=
    read_mem_stumpSpace (Graded.mat A) (Graded.row b) .hole (Nat.zero_le k)
  intro h
  have hz := (Submodule.mem_dualCoannihilator _).mp (h hc) _
    (le_operatorHull _ W hb)
  have horder := ho.hasQuadratureOrder 1 (by omega)
  change (2:K)*(b ⬝ᵥ (Graded.nodes A)^1)=1 at horder
  rw [pow_one,←Graded.row_apply,hz,mul_zero] at horder
  exact zero_ne_one horder

/-- The effective rank budget is therefore unconditional for every
explicit tableau once its defect seed pays C(2). -/
theorem explicit_effective_paired_rank_budget
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {p j k d n m : ℕ}
    (ho : HasOrder p A b) (hj : 2≤j) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+k+m*d+1≤p) (ha : ∀ i l,i≤l → A i l=0) :
    let H := operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)
    let J := operatorHull (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b) k)
    effectiveRank (Graded.zeroSpace A j) J.dualCoannihilator+
      effectiveRank (stumpSpace (Graded.mat A) (Graded.row b) k) H.dualAnnihilator+n+m≤
      effectiveRank H J.dualCoannihilator :=
  tableau_effective_paired_rank_budget ho hd hp' hpay
    (explicit_defect_hull_not_orthogonal ho (by omega) hj hd ha)

/-- The unconditional budget lives in the origin-zero hyperplane of an
explicit tableau. Its seed ranks are the ranks visible to the other
hull, so invisible and aliased stages do not require assumptions. -/
theorem explicit_effective_seed_rank_stage_floor
    {s p j k d n m : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}
    (ho : HasOrder p A b) (hj : 2≤j) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+k+m*d+1≤p) (ha : ∀ i l,i≤l → A i l=0) :
    let H := operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)
    let J := operatorHull (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b) k)
    effectiveRank (Graded.zeroSpace A j) J.dualCoannihilator+
      effectiveRank (stumpSpace (Graded.mat A) (Graded.row b) k) H.dualAnnihilator+n+m+1≤s+1 := by
  let H := operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)
  let J := operatorHull (boundedStumpOperators (Graded.mat A) d)
    (stumpSpace (Graded.mat A) (Graded.row b) k)
  let Z := (LinearMap.proj (R:=K) (φ:=fun _ : Fin (s+1)=>K) 0).ker
  have hz : Z≠⊤ := by
    intro he
    have h : (1:Fin (s+1)→K)∈Z := by rw [he];trivial
    exact one_ne_zero (LinearMap.mem_ker.mp h)
  have hH : H≤Z := by
    apply operatorHull_le_of_invariant _ (Graded.origin_zeroSpace ha j)
    intro E hE v hv
    rcases hE with rfl|⟨t,ht,rfl⟩
    · change Graded.mat A v 0=0
      simp [Matrix.mulVec,dotProduct,ha 0 _ (Fin.zero_le _)]
    · change (Φ t A * v) 0=0
      have h : v 0=0 := LinearMap.mem_ker.mp hv
      simp [h]
  have h1 := Submodule.finrank_mono hH
  have h2 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hz)
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h2
  have h3 := explicit_effective_paired_rank_budget ho hj hd hp' hpay ha
  change effectiveRank (Graded.zeroSpace A j) J.dualCoannihilator+
    effectiveRank (stumpSpace (Graded.mat A) (Graded.row b) k) H.dualAnnihilator+n+m≤
      effectiveRank H J.dualCoannihilator at h3
  have hr : effectiveRank H J.dualCoannihilator≤finrank K H := by
    rw [effectiveRank_eq_finrank_sub]
    exact Nat.sub_le _ _
  change effectiveRank (Graded.zeroSpace A j) J.dualCoannihilator+
    effectiveRank (stumpSpace (Graded.mat A) (Graded.row b) k) H.dualAnnihilator+n+m+1≤s+1
  omega

end
end RKResearch.Certified.FilteredStump
