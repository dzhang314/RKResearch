module
public import RKCert.ReviewedNative.PolynomialTrackingTerminalLower
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace RKResearch.Certified.PolynomialTracking
open Polynomial
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem cubic_powerSum_bound {ι : Type*} (s : Finset ι) (y : ι→K) :
    (∑ i ∈ s,y i^3)^2≤(∑ i ∈ s,y i^2)^3 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s y (fun i=>y i^2)
  simp only [←pow_succ',←pow_mul] at h
  have hn : 0≤∑ i∈s,y i^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have h4 : (∑ i∈s,y i^4)≤(∑ i∈s,y i^2)^2 := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hh : y i^2≤∑ j∈s,y j^2 := Finset.single_le_sum (fun _ _=>sq_nonneg _) hi
    calc
      y i^4 = y i^2*y i^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  calc
    _ ≤ (∑ i∈s,y i^2)*(∑ i∈s,y i^4) := by
      exact h
    _ ≤ (∑ i∈s,y i^2)*(∑ i∈s,y i^2)^2 := mul_le_mul_of_nonneg_left h4 hn
    _ = _ := by ring

theorem cubic_coeff_obstruction (a b c S2 S3 : K)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : b^2<a*c)
    (h2 : S2=a^2+2*b) (h3 : S3=a^3+3*a*b+3*c) :
    S2^3<S3^2 := by
  have hs2 : 0<S2 := by rw [h2]; positivity
  have hq : 0<a+b/a := by positivity
  have hprod : S2*(a+b/a)<S3 := by
    have he : S2*(a+b/a)=a^3+3*a*b+2*b^2/a := by rw [h2]; field_simp; ring
    rw [he,h3]
    have hh : b^2/a<c := (div_lt_iff₀ ha).mpr (by simpa [mul_comm] using hab)
    rw [show 2*b^2/a=2*(b^2/a) by ring]
    linarith [div_pos (sq_pos_of_pos hb) ha]
  have hq2 : S2≤(a+b/a)^2 := by
    have he : (a+b/a)^2=S2+(b/a)^2 := by rw [h2]; field_simp; ring
    rw [he]; exact le_add_of_nonneg_right (sq_nonneg _)
  calc
    S2^3 = S2^2*S2 := by ring
    _ ≤ S2^2*(a+b/a)^2 := mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
    _ = (S2*(a+b/a))^2 := by ring
    _ < S3^2 := by nlinarith [mul_pos hs2 hq]

def reciprocalPolynomial {ι : Type*} (s : Finset ι) (y : ι→K) : K[X] :=
  ∏ i ∈ s, (1-C (y i)*X)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem reciprocal_newton123 {ι : Type*} (s : Finset ι) (y : ι→K) :
    let Q := reciprocalPolynomial s y
    Q.coeff 0=1 ∧ Q.coeff 1= -(∑ i∈s,y i) ∧
    (∑ i∈s,y i^2)=Q.coeff 1^2-2*Q.coeff 2 ∧
    (∑ i∈s,y i^3)= -(Q.coeff 1)^3+3*Q.coeff 1*Q.coeff 2-3*Q.coeff 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reciprocalPolynomial,coeff_one]
  | @insert i s hi ih =>
    let Q := reciprocalPolynomial s y
    have hp : reciprocalPolynomial (insert i s) y=Q*(1-C (y i)*X) := by
      unfold reciprocalPolynomial Q
      rw [Finset.prod_insert hi,mul_comm]
      rfl
    have h0 : (Q*(1-C (y i)*X)).coeff 0=Q.coeff 0 := by
      rw [mul_sub,mul_one,←mul_assoc,coeff_sub,coeff_mul_X_zero,sub_zero]
    have hn (n : ℕ) : (Q*(1-C (y i)*X)).coeff (n+1)=Q.coeff (n+1)-y i*Q.coeff n := by
      rw [mul_sub,mul_one,←mul_assoc,coeff_sub,coeff_mul_X,mul_comm Q (C (y i)),coeff_C_mul]
    rcases ih with ⟨hq0,hq1,hq2,hq3⟩
    change Q.coeff 0=1 at hq0
    change Q.coeff 1= -(∑ j∈s,y j) at hq1
    change (∑ j∈s,y j^2)=Q.coeff 1^2-2*Q.coeff 2 at hq2
    change (∑ j∈s,y j^3)= -(Q.coeff 1)^3+3*Q.coeff 1*Q.coeff 2-3*Q.coeff 3 at hq3
    dsimp only
    rw [hp]
    have hC1 := hn 0
    have hC2 := hn 1
    have hC3 := hn 2
    norm_num at hC1 hC2 hC3
    simp only [Finset.sum_insert hi,h0,hC1,hC2,hC3,hq0]
    refine ⟨True.intro,?_,?_,?_⟩
    · rw [hq1];ring
    · rw [hq2];ring
    · rw [hq3];ring

theorem reciprocal_no_cubic {ι : Type*} (s : Finset ι) (y : ι→K)
    (a b c : K) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : b^2<a*c)
    (h1 : (reciprocalPolynomial s y).coeff 1= -a)
    (h2 : (reciprocalPolynomial s y).coeff 2= -b)
    (h3 : (reciprocalPolynomial s y).coeff 3= -c) : False := by
  obtain ⟨_,_,hs2,hs3⟩ := reciprocal_newton123 s y
  rw [h1,h2] at hs2
  rw [h1,h2,h3] at hs3
  have h2' : (∑ i∈s,y i^2)=a^2+2*b := by rw [hs2];ring
  have h3' : (∑ i∈s,y i^3)=a^3+3*a*b+3*c := by rw [hs3];ring
  exact (not_lt_of_ge (cubic_powerSum_bound s y)) (cubic_coeff_obstruction a b c _ _ ha hb hc hab h2' h3')

def truncMoment (p j : ℕ) : K :=
  if j<p then ((j+1:ℕ):K)⁻¹ else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The three top annihilator equations depend on only the first
three reciprocal coefficients, regardless of the total number of nodes. -/
theorem reciprocal_terminal_equations (p r : ℕ) (hp : 5≤p)
    (x w : Fin (r+2)→K) (hx : ∀ i,x i≠0)
    (hm : ∀ k,1≤k→k≤p+r→(∑ i,w i*x i^k)=truncMoment p k) :
    let R := reciprocalPolynomial Finset.univ (fun i=>(x i)⁻¹)
    ∀ k,1≤k→k≤p-2→p-k≤4 →
      ∑ j∈Finset.range (p-k), R.coeff j*truncMoment p (k+j)=0 := by
  classical
  dsimp only
  let R := reciprocalPolynomial Finset.univ (fun i=>(x i)⁻¹)
  have hd : R.natDegree≤r+2 := by
    calc
      _ ≤ ∑ i : Fin (r+2), (1-C ((x i)⁻¹)*X : K[X]).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _ : Fin (r+2), 1 := by
        apply Finset.sum_le_sum
        intro i _
        exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simpa using natDegree_mul_le (p:=C ((x i)⁻¹)) (q:=X)))
      _ = _ := by simp
  have hz (i : Fin (r+2)) : R.eval (x i)=0 := by
    change (reciprocalPolynomial Finset.univ (fun i=>(x i)⁻¹)).eval (x i)=0
    rw [reciprocalPolynomial,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hx i]
  intro k hk hk' hk4
  calc
    _ = ∑ j∈Finset.range (r+4), R.coeff j*truncMoment p (k+j) := by
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro j hj hnot
        have hj' : p-k≤j := by simpa using hnot
        rw [truncMoment,ite_eq_right (by omega),mul_zero]
    _ = ∑ j∈Finset.range (r+4), ∑ i, w i*x i^k*(R.coeff j*x i^j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j≤r+2
      · rw [←hm (k+j) (by omega) (by omega),Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add]
        ring
      · have hq : R.coeff j=0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hq]
    _ = ∑ i, w i*x i^k*R.eval (x i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.mul_sum,←eval_eq_sum_range' (show R.natDegree<r+4 by omega)]
    _ = 0 := by simp [hz]

theorem terminal_exclude_boundary (p r : ℕ) (hp : 5≤p)
    (x w : Fin (r+2)→K) (hx : ∀ i,x i≠0)
    (hm : ∀ k,1≤k→k≤p+r→(∑ i,w i*x i^k)=truncMoment p k) : False := by
  let R := reciprocalPolynomial Finset.univ (fun i=>(x i)⁻¹)
  have hq0 : R.coeff 0=1 := (reciprocal_newton123 Finset.univ (fun i=>(x i)⁻¹)).1
  have H := reciprocal_terminal_equations p r hp x w hx hm
  have h1 := H (p-2) (by omega) (by omega) (by omega)
  have h2 := H (p-3) (by omega) (by omega) (by omega)
  have h3 := H (p-4) (by omega) (by omega) (by omega)
  change ∑ j∈Finset.range (p-(p-2)), R.coeff j*truncMoment p (p-2+j)=0 at h1
  change ∑ j∈Finset.range (p-(p-3)), R.coeff j*truncMoment p (p-3+j)=0 at h2
  change ∑ j∈Finset.range (p-(p-4)), R.coeff j*truncMoment p (p-4+j)=0 at h3
  rw [show p-(p-2)=2 by omega] at h1
  rw [show p-(p-3)=3 by omega] at h2
  rw [show p-(p-4)=4 by omega] at h3
  norm_num [Finset.sum_range_succ, truncMoment,show p-2+0<p by omega,
    show p-2+1<p by omega,show p-3+0<p by omega,
    show p-3+1<p by omega,show p-3+2<p by omega,
    show p-4+0<p by omega,show p-4+1<p by omega,
    show p-4+2<p by omega,show p-4+3<p by omega,hq0] at h1 h2 h3
  let P : K := (p:K)
  have hP : (5:K)≤P := by dsimp [P];exact_mod_cast hp
  have hP0 : P≠0 := by linarith
  have hP1 : P-1≠0 := by linarith
  have hP2 : P-2≠0 := by linarith
  have hP3 : P-3≠0 := by linarith
  let a := P/(P-1)
  let b := P/((P-2)*(P-1)^2)
  let c := P*(P^2-P+2)/((P-3)*(P-2)*(P-1)^3)
  have ha : 0<a := div_pos (by linarith) (by linarith)
  have hb : 0<b := div_pos (by linarith) (mul_pos (by linarith) (sq_pos_of_ne_zero hP1))
  have hc : 0<c := by
    dsimp [c]
    apply div_pos
    · apply mul_pos (by positivity)
      nlinarith
    · exact mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos (by linarith) _)
  have hab : b^2<a*c := by
    have he : a*c-b^2=P^2/((P-3)*(P-2)^2*(P-1)) := by
      dsimp [a,b,c]
      field_simp [hP1,hP2,hP3]; ring
    have hh : 0<P^2/((P-3)*(P-2)^2*(P-1)) := by
      apply div_pos (by positivity)
      exact mul_pos (mul_pos (by linarith) (sq_pos_of_ne_zero hP2)) (by linarith)
    linarith
  have solve (q u : K) (h : u+q/P=0) : q= -P*u := by
    have hh : q/P= -u := by linarith
    calc
      q = q/P*P := by field_simp [hP0]
      _ = -P*u := by rw [hh];ring
  -- The three equations are rewritten in terms of the scalar P.
  have hh1 : 1/(P-1)+R.coeff 1/P=0 := by
    rw [ite_eq_left (show 0<p by omega),Nat.cast_sub (show 2≤p by omega)] at h1
    convert h1 using 1; simp [P]; ring
  have hq1 : R.coeff 1= -a := by rw [solve _ _ hh1];dsimp [a];ring
  have hh2 : 1/(P-2)+R.coeff 1/(P-1)+R.coeff 2/P=0 := by
    rw [ite_eq_left (show 0<p by omega),Nat.cast_sub (show 3≤p by omega)] at h2
    convert h2 using 1; simp [P]; ring
  have hq2 : R.coeff 2= -b := by
    rw [hq1] at hh2
    rw [solve _ _ hh2]
    dsimp [a,b]
    field_simp [hP1,hP2]; ring
  have hh3 : 1/(P-3)+R.coeff 1/(P-2)+R.coeff 2/(P-1)+R.coeff 3/P=0 := by
    rw [ite_eq_left (show 0<p by omega),Nat.cast_sub (show 4≤p by omega)] at h3
    convert h3 using 1; simp [P]; ring
  have hq3 : R.coeff 3= -c := by
    rw [hq1,hq2] at hh3
    rw [solve _ _ hh3]
    dsimp [a,b,c]
    field_simp [hP1,hP2,hP3]; ring
  exact reciprocal_no_cubic Finset.univ (fun i=>(x i)⁻¹) a b c ha hb hc hab hq1 hq2 hq3

/-- Over any ordered field, the terminal moment rule at p≥5
needs at least r+3 nonzero nodes. -/
theorem terminal_cubic_lower {n : ℕ} (p r : ℕ) (hp : 5≤p)
    (x w : Fin n→K) (hx : Function.Injective x) (h0 : ∀ i,x i≠0)
    (hm : ∀ k,1≤k→k≤p+r→(∑ i,w i*x i^k)=truncMoment p k) :
    r+3≤n := by
  have hfirst : (∑ i,w i*x i) ≠ 0 := by
    have h := hm 1 (by omega) (by omega)
    simp [truncMoment,show 1<p by omega] at h
    rw [h]
    positivity
  have hhigh (j : ℕ) (hj : j≤r) : (∑ i,w i*x i^(p+j))=0 := by
    rw [hm _ (by omega) (by omega),truncMoment,ite_eq_right (by omega)]
  have hn := terminal_nonzero_nodes_lower p r x w hx h0 hfirst hhigh
  by_contra! h
  have he : n=r+2 := by omega
  subst n
  exact terminal_exclude_boundary p r hp x w h0 hm

end
end RKResearch.Certified.PolynomialTracking
