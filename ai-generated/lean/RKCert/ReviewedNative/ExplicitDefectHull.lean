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

/-- A strictly lower triangular invariant transport can be inverted
modulo any invariant subspace, without any assumption on its rank. -/
theorem strict_transport_mem (B : Matrix (Fin s) (Fin s) K)
    (hab : RKCert.StrictLower B) (H : Submodule K (Fin s→K))
    (hstable : ∀ w∈H,Graded.mat B w∈H) (v : Fin s→K)
    (hdiff : Graded.mat B v-v∈H) : v∈H := by
  let T : Module.End K (Fin s→K) := Graded.mat B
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
  exact strict_transport_mem B hab H hstable v hdiff

/-- In a lower triangular tableau, two distinct positive monomial
defects together generate the abscissa column. The common diagonal
part of the two transport operators cancels; their difference is
strictly lower triangular. -/
theorem lower_clock_mem_of_two_monomial_defects (A : Matrix (Fin s) (Fin s) K)
    (ha : ∀ i j,i<j → A i j=0) (H : Submodule K (Fin s→K))
    (hm : ∀ v∈H,Graded.mat A v∈H)
    (hc : ∀ v∈H,Graded.diag (Graded.nodes A) v∈H)
    {n m : ℕ} (hn : 0<n) (hm' : 0<m)
    (hne : (n:K)≠(m:K))
    (hnq : monomialStageDefect A n∈H) (hmq : monomialStageDefect A m∈H) :
    Graded.nodes A∈H := by
  let c := Graded.nodes A
  let B (k : ℕ) : Matrix (Fin s) (Fin s) K :=
    fun i j=>(c i^k)⁻¹*A i j*c j^(k-1)
  have hB (k : ℕ) (w : Fin s→K) :
      Graded.mat (B k) w = fun i=>(c i^k)⁻¹*(Graded.mat A (fun j=>c j^(k-1)*w j)) i := by
    funext i
    change (∑ j,( (c i^k)⁻¹*A i j*c j^(k-1))*w j)=
      (c i^k)⁻¹*(∑ j,A i j*(c j^(k-1)*w j))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hstab (k : ℕ) (w : Fin s→K) (hw : w∈H) : Graded.mat (B k) w∈H := by
    rw [hB]
    exact scalar_function_preserves c H hc (fun x=>(x^k)⁻¹)
      (hm _ (scalar_function_preserves c H hc (fun x=>x^(k-1)) hw))
  have hdiag (k : ℕ) (hk : 0<k) (i : Fin s) : B k i i=A i i*(c i)⁻¹ := by
    change (c i^k)⁻¹*A i i*c i^(k-1)=A i i*(c i)⁻¹
    by_cases hi : c i=0
    · simp [hi,zero_pow (by omega : k≠0)]
    · rw [show c i^k=c i^(k-1)*c i by rw [←pow_succ,show k-1+1=k by omega]]
      have hp : c i^(k-1)≠0 := pow_ne_zero _ hi
      field_simp
  have hres (k : ℕ) (hk : 0<k) (hq : monomialStageDefect A k∈H) :
      ((k+1:ℕ):K) • Graded.mat (B k) c-c∈H := by
    have h := scalar_function_preserves c H hc (fun x=>(x^k)⁻¹) hq
    convert h using 1
    funext i
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hB]
    change ((k+1:ℕ):K)*((c i^k)⁻¹*(Graded.mat A (fun j=>c j^(k-1)*c j)) i)-c i =
      (c i^k)⁻¹*(((k+1:ℕ):K)*(Graded.mat A (c^k)) i-c i^(k+1))
    have he : (fun j=>c j^(k-1)*c j)=c^k := by
      funext j
      rw [←pow_succ,show k-1+1=k by omega,Pi.pow_apply]
    rw [he,pow_succ,mul_sub]
    by_cases hi : c i=0
    · simp [hi,zero_pow (by omega : k≠0)]
    · rw [←mul_assoc (c i^k)⁻¹ (c i^k) (c i),inv_mul_cancel₀ (pow_ne_zero _ hi),one_mul]
      ring
  let a : K := (n+1:ℕ)
  let b : K := (m+1:ℕ)
  have hab : b-a≠0 := by
    dsimp [a,b]
    push_cast
    intro h
    exact hne (add_right_cancel (sub_eq_zero.mp h).symm)
  let D : Matrix (Fin s) (Fin s) K := fun i j=>(b-a)⁻¹*a*b*(B n i j-B m i j)
  have hD (w : Fin s→K) : Graded.mat D w =
      ((b-a)⁻¹*a*b) • (Graded.mat (B n) w-Graded.mat (B m) w) := by
    funext i
    change (∑ j,((b-a)⁻¹*a*b*(B n i j-B m i j))*w j)=
      ((b-a)⁻¹*a*b)*((∑ j,B n i j*w j)-(∑ j,B m i j*w j))
    rw [mul_sub,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hstrict : RKCert.StrictLower D := by
    intro i j hij
    change (b-a)⁻¹*a*b*(B n i j-B m i j)=0
    rcases lt_or_eq_of_le hij with h|h
    · simp [B,ha i j h]
    · have he : i=j := Fin.ext h
      subst j
      rw [hdiag n hn,hdiag m hm',sub_self,mul_zero]
  have hdiff : Graded.mat D c-c∈H := by
    have hh := H.smul_mem (b-a)⁻¹
      (H.sub_mem (H.smul_mem b (hres n hn hnq)) (H.smul_mem a (hres m hm' hmq)))
    rw [hD]
    convert hh using 1
    funext i
    change ((b-a)⁻¹*a*b)*(Graded.mat (B n) c i-Graded.mat (B m) c i)-c i =
      (b-a)⁻¹*(b*(a*Graded.mat (B n) c i-c i)-a*(b*Graded.mat (B m) c i-c i))
    field_simp
    ring
  exact strict_transport_mem D hstrict H (fun w hw=>by
    rw [hD]
    exact H.smul_mem _ (H.sub_mem (hstab n w hw) (hstab m w hw))) c hdiff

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

/-- In a common invariant space, the positive-degree monomial
defects are contained whenever the abscissa column is contained. -/
theorem monomial_defect_mem_of_clock_mem (A : Matrix (Fin s) (Fin s) K)
    (H : Submodule K (Fin s→K))
    (hm : ∀ v∈H,Graded.mat A v∈H)
    (hc : ∀ v∈H,Graded.diag (Graded.nodes A) v∈H)
    {n : ℕ} (hn : 0<n) (h : Graded.nodes A∈H) :
    monomialStageDefect A n∈H := by
  let c := Graded.nodes A
  have hcv : c^n∈H := by
    have hh := scalar_function_preserves c H hc (fun x=>x^(n-1)) h
    convert hh using 1
    funext i
    change c i^n=c i^(n-1)*c i
    rw [←pow_succ,show n-1+1=n by omega]
  have hq : ((n+1:ℕ):K) • Graded.mat A (c^n)-Graded.diag c (c^n)∈H :=
    H.sub_mem (H.smul_mem _ (hm _ hcv)) (hc _ hcv)
  convert hq using 1
  funext i
  simp [monomialStageDefect,c,pow_succ']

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
      exact monomial_defect_mem_of_clock_mem A H
        (fun v hv=>operatorHull_invariant G _ hA hv)
        (fun v hv=>operatorHull_invariant G _ hclock hv) hn hc
    · exact fun E he=>operatorHull_invariant G _ he
  · apply operatorHull_le_of_invariant G
    · rw [Submodule.span_singleton_le_iff_mem]
      change c∈operatorHull G (K∙q)
      exact explicit_clock_mem_of_monomial_defect_mem A ha (operatorHull G (K∙q))
        (fun v hv=>operatorHull_invariant G _ hA hv) (fun v hv=>operatorHull_invariant G _ hclock hv)
        n hn (le_operatorHull G _ (Submodule.mem_span_singleton_self q))
    · exact fun E he=>operatorHull_invariant G _ he

/-- The invariant hull of two distinct positive-degree monomial
defects equals the clock hull in every lower triangular tableau. -/
theorem lower_monomial_pair_hull_eq_clock_hull (A : Matrix (Fin s) (Fin s) K)
    (ha : ∀ i j,i<j → A i j=0) {d n m : ℕ} (hd : 0<d)
    (hn : 0<n) (hm : 0<m) (hne : (n:K)≠(m:K)) :
    operatorHull (boundedDefectOperators A d)
      ((K∙monomialStageDefect A n)⊔(K∙monomialStageDefect A m)) =
    operatorHull (boundedDefectOperators A d) (K∙Graded.nodes A) := by
  let G := boundedDefectOperators A d
  let c := Graded.nodes A
  let U := (K∙monomialStageDefect A n)⊔(K∙monomialStageDefect A m)
  have hclock : Graded.diag c∈G := by
    right
    refine ⟨.leaf ◂ .leaf,?_ ,?_⟩
    · change 2≤d+1
      omega
    · simp [Φ,c]
  have hA : Graded.mat A∈G := Or.inl rfl
  apply le_antisymm
  · apply operatorHull_le_of_invariant G
    · apply sup_le
      all_goals
        rw [Submodule.span_singleton_le_iff_mem]
        apply monomial_defect_mem_of_clock_mem A (operatorHull G (K∙c))
          (fun v hv=>operatorHull_invariant G (K∙c) hA hv)
          (fun v hv=>operatorHull_invariant G (K∙c) hclock hv)
        · omega
        · exact le_operatorHull G _ (Submodule.mem_span_singleton_self c)
    · exact fun E he=>operatorHull_invariant G _ he
  · apply operatorHull_le_of_invariant G
    · rw [Submodule.span_singleton_le_iff_mem]
      apply lower_clock_mem_of_two_monomial_defects A ha (operatorHull G U)
        (fun v hv=>operatorHull_invariant G _ hA hv)
        (fun v hv=>operatorHull_invariant G _ hclock hv) hn hm hne
      · exact le_operatorHull G _ ((le_sup_left : (K∙monomialStageDefect A n)≤U) (Submodule.mem_span_singleton_self _))
      · exact le_operatorHull G _ ((le_sup_right : (K∙monomialStageDefect A m)≤U) (Submodule.mem_span_singleton_self _))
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

/-- The order-two quadrature identity observes the abscissa
in any forward hull containing it. -/
theorem clock_hull_not_orthogonal
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {p k d : ℕ}
    {U : Submodule K (Fin s→K)}
    (ho : HasOrder p A b) (hp : 2≤p)
    (hc : Graded.nodes A∈operatorHull (boundedDefectOperators A d) U) :
    ¬ operatorHull (boundedDefectOperators A d) U≤
      (operatorHull (boundedStumpOperators (Graded.mat A) d)
        (stumpSpace (Graded.mat A) (Graded.row b) k)).dualCoannihilator := by
  let W := stumpSpace (Graded.mat A) (Graded.row b) k
  have hb : Graded.row b∈W :=
    read_mem_stumpSpace (Graded.mat A) (Graded.row b) .hole (Nat.zero_le k)
  intro h
  have hz := (Submodule.mem_dualCoannihilator _).mp (h hc) _
    (le_operatorHull _ W hb)
  have horder := ho.hasQuadratureOrder 1 (by omega)
  change (2:K)*(b ⬝ᵥ (Graded.nodes A)^1)=1 at horder
  rw [pow_one,←Graded.row_apply,hz,mul_zero] at horder
  exact zero_ne_one horder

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
  exact clock_hull_not_orthogonal ho hp hc

/-- Two primitive defects suffice for an observable hull even with
implicit diagonal entries, provided the tableau is lower triangular. -/
theorem lower_defect_hull_not_orthogonal
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {p j k d : ℕ}
    (ho : HasOrder p A b) (hp : 2≤p) (hj : 3≤j) (hd : 0<d)
    (ha : ∀ i l,i<l → A i l=0) :
    ¬ operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)≤
      (operatorHull (boundedStumpOperators (Graded.mat A) d)
        (stumpSpace (Graded.mat A) (Graded.row b) k)).dualCoannihilator := by
  let G := boundedDefectOperators A d
  let U := Graded.zeroSpace A j
  let Q := (K∙monomialStageDefect A 1)⊔(K∙monomialStageDefect A 2)
  have hQ : Q≤U := by
    apply sup_le
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Graded.zeroSpace_mono A (by omega : 1+1≤j) (Graded.monomialStageDefect_mem A 1)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Graded.zeroSpace_mono A (by omega : 2+1≤j) (Graded.monomialStageDefect_mem A 2)
  have hh : operatorHull G Q≤operatorHull G U :=
    operatorHull_le_of_invariant G (hQ.trans (le_operatorHull G U))
      (fun E he=>operatorHull_invariant G U he)
  have he : ((1:ℕ):K)≠((2:ℕ):K) := by
    rw [show (2:ℕ)=1+1 by decide,Nat.cast_add,Nat.cast_one]
    intro h
    exact one_ne_zero (add_left_cancel (show (1:K)+1=1+0 by rw [←h,add_zero]))
  rw [lower_monomial_pair_hull_eq_clock_hull A ha hd (by decide : 0<(1:ℕ))
    (by decide : 0<(2:ℕ)) he] at hh
  exact clock_hull_not_orthogonal ho hp
    (hh (le_operatorHull G _ (Submodule.mem_span_singleton_self (Graded.nodes A))))

/-- Unconditional paired-rank budget for lower triangular tableaux,
one defect grade later than the explicit version. -/
theorem lower_effective_paired_rank_budget
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {p j k d n m : ℕ}
    (ho : HasOrder p A b) (hj : 3≤j) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+k+m*d+1≤p) (ha : ∀ i l,i<l → A i l=0) :
    let H := operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)
    let J := operatorHull (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b) k)
    effectiveRank (Graded.zeroSpace A j) J.dualCoannihilator+
      effectiveRank (stumpSpace (Graded.mat A) (Graded.row b) k) H.dualAnnihilator+n+m≤
      effectiveRank H J.dualCoannihilator :=
  tableau_effective_paired_rank_budget ho hd hp' hpay
    (lower_defect_hull_not_orthogonal ho (by omega) hj hd ha)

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
