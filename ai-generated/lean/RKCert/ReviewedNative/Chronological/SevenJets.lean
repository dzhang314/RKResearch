module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-! # Finite common-residual obstruction

The input is the result of chronological elimination and subtraction of the
second row's shared residual. Only stages and coefficients 0 through 6 are
used. This file deliberately has no dependence on RK, topology or polynomials.
-/
namespace RKResearch.SevenJets
open scoped BigOperators

variable {K : Type*} [Field K]

def impulse (k : ℕ) : K := if k = 0 then 1 else 0

def shift (f : ℕ → K) : ℕ → K
  | 0 => 0
  | k+1 => f k

@[simp] theorem shift_zero (f : ℕ → K) : shift f 0 = 0 := rfl
@[simp] theorem shift_succ (f : ℕ → K) (k : ℕ) : shift f (k+1) = f k := rfl

private theorem impulse_pos {k : ℕ} (h : 0 < k) : (impulse k : K) = 0 := by
  simp [impulse, Nat.ne_of_gt h]

private theorem shift_pos (f : ℕ → K) {k : ℕ} (h : 0 < k) :
    shift f k = f (k-1) := by
  cases k with
  | zero => omega
  | succ k => rfl

structure Packet (K : Type*) [Field K] where
  h : ℕ → ℕ → K
  x : ℕ → K
  u : ℕ → K
  B : ℕ → ℕ → K
  first : ∀ k < 7, h 0 k = impulse k
  derivative : ∀ i, 2 ≤ i → i < 7 → ∀ k < 6,
    ((k+1 : ℕ) : K) * h i (k+1) = x i * h i k + u i * h 1 k
  causal : ∀ i, 2 ≤ i → i < 7 → ∀ k < 6,
    h i (k+1) = ∑ j ∈ Finset.range i, B i j * h j k
  occupied : ∀ k, k = 2 ∨ k = 4 → ∃ i < 7, h i k ≠ 0
  independentPrefix : ∀ i, 2 ≤ i → i < 5 →
    ¬ ∃ a : ℕ → K, ∀ k < 7, h i k = ∑ j ∈ Finset.range i, a j * h j k

def Paid (K : Type*) [Field K] : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 7 → (n : K) ≠ 0

private theorem Packet.causal2 (J : Packet K) {k : ℕ} (hk : k < 6) :
    J.h 2 (k+1) = J.B 2 0 * J.h 0 k + J.B 2 1 * J.h 1 k := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    using J.causal 2 (by decide) (by decide) k hk

private theorem Packet.causal3 (J : Packet K) {k : ℕ} (hk : k < 6) :
    J.h 3 (k+1) = J.B 3 0 * J.h 0 k + J.B 3 1 * J.h 1 k +
      J.B 3 2 * J.h 2 k := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    using J.causal 3 (by decide) (by decide) k hk

private theorem Packet.causal4 (J : Packet K) {k : ℕ} (hk : k < 6) :
    J.h 4 (k+1) = J.B 4 0 * J.h 0 k + J.B 4 1 * J.h 1 k +
      J.B 4 2 * J.h 2 k + J.B 4 3 * J.h 3 k := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    using J.causal 4 (by decide) (by decide) k hk

/-- A blank pair at row 1 cannot hide its second blank in later rows. -/
private theorem noBlank (J : Packet K) (P : Paid K) {k : ℕ}
    (hk : k = 1 ∨ k = 3) (a : J.h 1 k = 0) (b : J.h 1 (k+1) = 0) : False := by
  classical
  have aux : ∀ i < 7, J.h i (k+1) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      by_cases hi' : 2 ≤ i
      · have em : (∑ j ∈ Finset.range i, J.B i j * J.h j (k+1)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have ji := Finset.mem_range.mp hj
          rw [ih j ji (by omega), mul_zero]
        have e : J.h i ((k+1)+1) = 0 := (J.causal i hi' hi (k+1) (by omega)).trans em
        have hx : 0 = J.x i * J.h i (k+1) := by
          simpa only [e, b, mul_zero, add_zero] using
            J.derivative i hi' hi (k+1) (by omega)
        by_cases z : J.x i = 0
        · have hm : ((k+1 : ℕ) : K) * J.h i (k+1) = 0 := by
            simpa only [z, a, zero_mul, mul_zero, add_zero] using
              J.derivative i hi' hi k (by omega)
          exact (mul_eq_zero.mp hm).resolve_left (P (k+1) (by omega) (by omega))
        · exact (mul_eq_zero.mp hx.symm).resolve_left z
      · have eq : i = 0 ∨ i = 1 := by omega
        rcases eq with rfl | rfl
        · exact (J.first (k+1) (by omega)).trans (impulse_pos (by omega))
        · exact b
  obtain ⟨i, hi, nz⟩ := J.occupied (k+1) (by omega)
  exact nz (aux i hi)

private theorem Packet.no2 (J : Packet K) (a : K)
    (h : ∀ k < 7, J.h 2 k = a * impulse k) : False := by
  apply J.independentPrefix 2 (by decide) (by decide)
  refine ⟨fun j => if j = 0 then a else 0, ?_⟩
  intro k hk
  simpa [Finset.sum_range_succ, J.first k hk] using h k hk

private theorem Packet.no3 (J : Packet K) (a b : K)
    (h : ∀ k < 7, J.h 3 k = a * impulse k + b * J.h 2 k) : False := by
  apply J.independentPrefix 3 (by decide) (by decide)
  refine ⟨fun j => if j = 0 then a else if j = 2 then b else 0, ?_⟩
  intro k hk
  simpa [Finset.sum_range_succ, J.first k hk] using h k hk

private theorem Packet.no4 (J : Packet K) (a b d : K)
    (h : ∀ k < 7, J.h 4 k = a * impulse k + b * J.h 2 k + d * J.h 3 k) : False := by
  apply J.independentPrefix 4 (by decide) (by decide)
  refine ⟨fun j => if j = 0 then a else if j = 2 then b else if j = 3 then d else 0, ?_⟩
  intro k hk
  simpa [Finset.sum_range_succ, J.first k hk] using h k hk

/-! The two polynomial identity certificates, written without any field
division. Their independent exact replay checks the `linear_combination`
coefficients and evaluations at the specified points. -/

private theorem clearQuadratic {k c l x u e g f₀ f₁ f₂ : K}
    (r₁ : (k-1-l)*f₁ = c*f₀) (r₂ : (k-l)*f₂ = c*f₁)
    (rd : (k+1)*(e*f₂+g*f₁) = x*(e*f₁+g*f₀)+u*f₂) :
    (c^2*((1+l)*e-u) + c*(k-l)*((2+l)*g+(c-x)*e) +
      (k-l)*(k-1-l)*((c-x)*g))*f₂ = 0 := by
  linear_combination c^2 * rd +
    (c*((2+l)*g+(c-x)*e)+((c-x)*g)*(k-1-l)-c^2*e) * r₂ +
    (c*((c-x)*g)-c^2*g) * r₁

private def quad (c l a b d k : K) : K :=
  c^2*a + c*(k-l)*b + (k-l)*(k-1-l)*d

private theorem quadraticZero {c l a b d : K} (hc : c ≠ 0) (h₂ : (2 : K) ≠ 0)
    (e₂ : quad c l a b d 2 = 0) (e₃ : quad c l a b d 3 = 0)
    (e₄ : quad c l a b d 4 = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  unfold quad at e₂ e₃ e₄
  have hd : 2*d = 0 := by linear_combination e₄ - 2*e₃ + e₂
  have d0 := (mul_eq_zero.mp hd).resolve_left h₂
  simp only [d0, mul_zero, add_zero] at e₂ e₃
  have hb : c*b = 0 := by linear_combination e₃ - e₂
  have b0 := (mul_eq_zero.mp hb).resolve_left hc
  have ha : c^2*a = 0 := by simpa only [b0, mul_zero, add_zero] using e₂
  exact ⟨(mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ hc), b0, d0⟩

private def cubic (a b d e k : K) : K :=
  a + b*(k+2) + (d+e*k)*(k+1)*(k+2)

private theorem clearCubic {k c x gain u v w fprev fval Eprev Eval Enext : K}
    (rf : (k+2)*fval = c*fprev)
    (re : (k+1)*Enext = c*Eval) (rp : k*Eval = c*Eprev)
    (rm : Eval = (k+1)*(k+2)*fval)
    (rd : (k+1)*(u*fval+v*Enext+w*Eval) =
      x*(u*fprev+v*Eval+w*Eprev)+gain*fval) :
    cubic (-c*(u+gain)) ((c-x)*u) (c*(c-x)*v+c*w) ((c-x)*w) k * fval = 0 := by
  unfold cubic
  linear_combination c*rd - (c*v)*re - (x*u)*rf - (x*w)*rp -
    (c*(c-x)*v+c*w+(c-x)*w*k)*rm

private theorem cubicZero {a b d e : K} (h₂ : (2 : K) ≠ 0) (h₆ : (6 : K) ≠ 0)
    (e₂ : cubic a b d e 2 = 0) (e₃ : cubic a b d e 3 = 0)
    (e₄ : cubic a b d e 4 = 0) (e₅ : cubic a b d e 5 = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0 := by
  unfold cubic at e₂ e₃ e₄ e₅
  have he : 6*e = 0 := by linear_combination e₅ - 3*e₄ + 3*e₃ - e₂
  have e0 := (mul_eq_zero.mp he).resolve_left h₆
  simp only [e0, zero_mul, add_zero] at e₂ e₃ e₄
  have hd : 2*d = 0 := by linear_combination e₄ - 2*e₃ + e₂
  have d0 := (mul_eq_zero.mp hd).resolve_left h₂
  simp only [d0, zero_mul, add_zero] at e₂ e₃
  have hb : b = 0 := by linear_combination e₃ - e₂
  exact ⟨by simpa only [hb, zero_mul, add_zero] using e₂, hb, d0, e0⟩

private theorem stageTwoCoupling (J : Packet K) (P : Paid K) : J.B 2 1 ≠ 0 := by
  classical
  intro bz
  have sub (k : ℕ) (hk : k < 6) :
      J.h 2 (k+1) = J.B 2 0 * impulse k := by
    rw [J.causal2 hk, J.first k (by omega), bz, zero_mul, add_zero]
  have subz (k : ℕ) (hk : 0 < k) (hk' : k < 6) : J.h 2 (k+1) = 0 := by
    rw [sub k hk', impulse_pos hk, mul_zero]
  by_cases uz : J.u 2 = 0
  · have d0 : J.B 2 0 = J.x 2 * J.h 2 0 := by
      simpa [impulse, sub 0 (by decide), uz] using
        J.derivative 2 (by decide) (by decide) 0 (by decide)
    have d1 : 0 = J.x 2 * J.B 2 0 := by
      simpa [impulse, subz 1 (by decide) (by decide), sub 0 (by decide), uz] using
        J.derivative 2 (by decide) (by decide) 1 (by decide)
    have ba : J.B 2 0 = 0 := by
      by_cases xz : J.x 2 = 0
      · simpa [xz] using d0
      · exact (mul_eq_zero.mp d1.symm).resolve_left xz
    apply J.no2 (J.h 2 0)
    intro k hk
    cases k with
    | zero => simp [impulse]
    | succ k => simpa [impulse, ba] using sub k (by omega)
  · have blank (k : ℕ) (hk : k = 3 ∨ k = 4) : J.h 1 k = 0 := by
      have hp : J.h 2 k = 0 := by
        rcases hk with rfl | rfl
        · exact subz 2 (by decide) (by decide)
        · exact subz 3 (by decide) (by decide)
      have hz : 0 = J.u 2 * J.h 1 k := by
        simpa only [subz k (by omega) (by omega), hp, mul_zero, zero_add] using
          J.derivative 2 (by decide) (by decide) k (by omega)
      exact (mul_eq_zero.mp hz.symm).resolve_left uz
    exact noBlank J P (Or.inr rfl) (blank 3 (Or.inl rfl)) (blank 4 (Or.inr rfl))


set_option maxHeartbeats 2000000 in
/-- Seven independent truncated jets cannot share a single residual
direction for multiplication and the chronological primitive. -/
theorem Packet.impossible (J : Packet K) (P : Paid K) : False := by
  classical
  have two : (2 : K) ≠ 0 := by simpa using P 2 (by decide) (by decide)
  have three : (3 : K) ≠ 0 := by simpa using P 3 (by decide) (by decide)
  have six : (6 : K) ≠ 0 := by simpa using P 6 (by decide) (by decide)
  let b := J.B 2 1
  have bnz : b ≠ 0 := stageTwoCoupling J P
  let c := J.x 2
  let r := J.h 2 0
  let δ := J.B 2 0 / b
  let f : ℕ → K := fun k => J.h 1 k + δ*impulse k
  let l := J.u 2 / b - 1
  have db : δ*b = J.B 2 0 := div_mul_cancel₀ _ bnz
  have lb : (l+1)*b = J.u 2 := by
    dsimp only [l]
    rw [sub_add_cancel, div_mul_cancel₀ _ bnz]
  have h1 (k : ℕ) : J.h 1 k = f k - δ*impulse k := by
    dsimp only [f]
    ring
  have h1pos (k : ℕ) (hk : 0 < k) : J.h 1 k = f k := by
    rw [h1, impulse_pos hk, mul_zero, sub_zero]
  have h2S (k : ℕ) (hk : k < 6) : J.h 2 (k+1) = b*f k := by
    rw [J.causal2 hk, J.first k (by omega), h1]
    change J.B 2 0 * impulse k + b*(f k - δ*impulse k) = b*f k
    linear_combination -(impulse k : K) * db
  have h2 (k : ℕ) (hk : k < 7) : J.h 2 k = r*impulse k + b*shift f k := by
    cases k with
    | zero => simp [impulse, r]
    | succ k =>
      simpa only [impulse_pos (Nat.zero_lt_succ k), mul_zero, zero_add, shift_succ]
        using h2S k (by omega)
  have recur (k : ℕ) (hk : k ≤ 4) : ((k : K)+1-l)*f (k+1) = c*f k := by
    have d : ((k : K)+2)*(b*f (k+1)) = c*(b*f k) + J.u 2*f (k+1) := by
      have h := J.derivative 2 (by decide) (by decide) (k+1) (by omega)
      rw [h2S (k+1) (by omega), h2S k (by omega), h1pos (k+1) (by omega)] at h
      push_cast at h
      dsimp only [c]
      linear_combination h
    have hh : b*(((k : K)+1-l)*f (k+1) - c*f k) = 0 := by
      linear_combination d - f (k+1)*lb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left bnz)
  have front : f 1 ≠ 0 ∨ f 2 ≠ 0 := by
    by_cases a : f 1 = 0
    · by_cases d : f 2 = 0
      · exact False.elim <| noBlank J P (Or.inl rfl)
          ((h1pos 1 (by decide)).trans a) ((h1pos 2 (by decide)).trans d)
      · exact Or.inr d
    · exact Or.inl a
  have cnz : c ≠ 0 := by
    intro cz
    have hlam : l = 1 ∨ l = 2 := by
      rcases front with a | d
      · have eq : ((1 : K)-l)*f 1 = 0 := by simpa [cz] using recur 0 (by decide)
        exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right a)).symm
      · have eq : ((2 : K)-l)*f 2 = 0 := by
          have zz := recur 1 (by decide)
          rw [cz,zero_mul] at zz
          norm_num at zz ⊢
          exact zz
        exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right d)).symm
    have e3 : ((3 : K)-l)*f 3 = 0 := by
      have z := recur 2 (by decide)
      rw [cz,zero_mul] at z
      norm_num at z ⊢
      exact z
    have e4 : ((4 : K)-l)*f 4 = 0 := by
      have z := recur 3 (by decide)
      rw [cz,zero_mul] at z
      norm_num at z ⊢
      exact z
    have e3' : f 3 = 0 := by
      rcases hlam with h | h
      · have eq : (2 : K)*f 3 = 0 := by linear_combination e3 + f 3*h
        exact (mul_eq_zero.mp eq).resolve_left two
      · have eq : f 3 = 0 := by linear_combination e3 + f 3*h
        exact eq
    have e4' : f 4 = 0 := by
      rcases hlam with h | h
      · have eq : (3 : K)*f 4 = 0 := by linear_combination e4 + f 4*h
        exact (mul_eq_zero.mp eq).resolve_left three
      · have eq : (2 : K)*f 4 = 0 := by linear_combination e4 + f 4*h
        exact (mul_eq_zero.mp eq).resolve_left two
    exact noBlank J P (Or.inr rfl)
      ((h1pos 3 (by decide)).trans e3') ((h1pos 4 (by decide)).trans e4')
  have recZero (k : ℕ) (hk : k ≤ 4) (z : f (k+1) = 0) : f k = 0 := by
    have eq : c*f k = 0 := by simpa only [z, mul_zero] using (recur k hk).symm
    exact (mul_eq_zero.mp eq).resolve_left cnz
  have f2 : f 2 ≠ 0 := by
    intro h
    exact front.elim (fun h1' => h1' (recZero 1 (by decide) h)) (fun h2' => h2' h)
  have fnz (k : ℕ) : 2 ≤ k → k ≤ 5 → f k ≠ 0 := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro lo hi
      by_cases eq : k = 2
      · simpa only [eq] using f2
      · intro hz
        have h : f ((k-1)+1) = 0 := by rwa [show (k-1)+1=k by omega]
        exact ih (k-1) (by omega) (by omega) (by omega) (recZero (k-1) (by omega) h)

  -- The fourth jet, with a potentially new linear and quadratic shift.
  let s := J.h 3 0
  let e := J.B 3 1
  let g := J.B 3 2*b
  let d := J.B 3 0 - e*δ + J.B 3 2*r
  have h3 (k : ℕ) (hk : k < 7) :
      J.h 3 k = s*impulse k + d*shift impulse k + e*shift f k + g*shift (shift f) k := by
    cases k with
    | zero => simp [impulse, s]
    | succ k =>
      rw [J.causal3 (k := k) (by omega), J.first k (by omega), h1 k, h2 k (by omega)]
      simp only [impulse_pos (Nat.zero_lt_succ k), shift_succ, mul_zero, zero_add]
      dsimp only [d,e,g]
      ring
  have h3hi (k : ℕ) (hk : k ≤ 4) :
      J.h 3 ((k+1)+1) = e*f (k+1)+g*f k := by
    rw [h3 ((k+1)+1) (by omega)]
    simp only [shift_succ, impulse_pos (show 0 < (k+1)+1 by omega),
      impulse_pos (show 0 < k+1 by omega), mul_zero, zero_add]
  have h31 : J.h 3 1 = d+e*f 0 := by
    simpa [impulse] using h3 1 (by decide)
  have qread (n : ℕ) (hn : n ≤ 2) :
      quad c l ((1+l)*e-J.u 3) ((2+l)*g+(c-J.x 3)*e) ((c-J.x 3)*g)
        ((n : K)+2) = 0 := by
    let k : K := (n : K)+2
    have r1 : (k-1-l)*f (n+1)=c*f n := by
      dsimp only [k]
      linear_combination (recur n (by omega))
    have r2 : (k-l)*f ((n+1)+1)=c*f (n+1) := by
      have h := recur (n+1) (by omega)
      push_cast at h
      dsimp only [k]
      linear_combination h
    have rd : (k+1)*(e*f ((n+1)+1)+g*f (n+1)) =
        J.x 3*(e*f (n+1)+g*f n)+J.u 3*f ((n+1)+1) := by
      have h := J.derivative 3 (by decide) (by decide) ((n+1)+1) (by omega)
      rw [h3hi (n+1) (by omega), h3hi n (by omega), h1pos ((n+1)+1) (by omega)] at h
      push_cast at h
      dsimp only [k]
      linear_combination h
    exact (mul_eq_zero.mp (clearQuadratic r1 r2 rd)).resolve_right (fnz _ (by omega) (by omega))
  obtain ⟨Q0,Q1,Q2⟩ := quadraticZero cnz two
    (l := l) (a := (1+l)*e-J.u 3) (b := (2+l)*g+(c-J.x 3)*e) (d := (c-J.x 3)*g)
    (by simpa using qread 0 (by decide))
    (by have z := qread 1 (by decide); norm_num at z ⊢; exact z)
    (by have z := qread 2 (by decide); norm_num at z ⊢; exact z)
  have cap3 : J.x 3*d + l*g*f 0 = 0 := by
    have mid : (2 : K)*(e*f 1+g*f 0) = J.x 3*(d+e*f 0)+J.u 3*f 1 := by
      simpa [h3hi 0 (by decide), h31, h1pos 1 (by decide)] using
        J.derivative 3 (by decide) (by decide) 1 (by decide)
    have low : ((1 : K)-l)*f 1 = c*f 0 := by simpa using recur 0 (by decide)
    linear_combination -mid + f 1*Q0 + f 0*Q1 + e*low
  have gnz : g ≠ 0 := by
    intro gz
    have dz : d = 0 := by
      by_cases xz : J.x 3 = 0
      · have ez : e = 0 := by
          apply (mul_eq_zero.mp ?_).resolve_left cnz
          simpa [xz,gz] using Q1
        have uz : J.u 3 = 0 := by simpa [ez] using Q0
        have dd : J.h 3 1 = 0 := by
          simpa [xz,uz] using J.derivative 3 (by decide) (by decide) 0 (by decide)
        simpa [h31,ez] using dd
      · exact (mul_eq_zero.mp (by simpa [gz] using cap3)).resolve_left xz
    apply J.no3 (s - (e/b)*r) (e/b)
    intro k hk
    rw [h3 k hk, h2 k hk]
    have hmul : e/b*b = e := div_mul_cancel₀ _ bnz
    linear_combination
      (shift impulse k : K)*dz + (shift (shift f) k)*gz - (shift f k)*hmul
  have xeq : J.x 3 = c := (sub_eq_zero.mp ((mul_eq_zero.mp Q2).resolve_right gnz)).symm
  have leq : l = -2 := by
    have prod : (2+l)*g = 0 := by simpa [xeq] using Q1
    have eq := (mul_eq_zero.mp prod).resolve_right gnz
    linear_combination eq
  let μ := 2*f 0
  have cd : c*d = g*μ := by
    rw [xeq,leq] at cap3
    dsimp only [μ]
    linear_combination cap3
  have R (n : ℕ) (hn : n ≤ 4) : ((n : K)+3)*f (n+1) = c*f n := by
    have rr := recur n hn
    rw [leq] at rr
    linear_combination rr


  -- Write the fourth jet using a truncated exponential with constant μ.
  let E : ℕ → K := fun k => μ*impulse k + μ*c*shift impulse k + c^2*shift (shift f) k
  have E0 : E 0 = μ := by simp [E, impulse]
  have E1 : E 1 = μ*c := by simp [E, impulse]
  have Ehi (k : ℕ) : E ((k+1)+1) = c^2*f k := by
    simp only [E, shift_succ, impulse_pos (show 0 < (k+1)+1 by omega),
      impulse_pos (show 0 < k+1 by omega), mul_zero, zero_add]
  have Ed (k : ℕ) (hk : k ≤ 5) : ((k : K)+1)*E (k+1) = c*E k := by
    cases k with
    | zero => simp [E0,E1,mul_comm]
    | succ k =>
      cases k with
      | zero =>
        rw [Ehi 0,E1]
        dsimp only [μ]
        push_cast
        ring
      | succ k =>
        rw [Ehi (k+1),Ehi k]
        have h := R k (by omega)
        push_cast
        linear_combination c^2*h
  have Em (k : ℕ) (hk : k ≤ 3) :
      E ((k+1)+1) = ((k : K)+3)*((k : K)+4)*f ((k+1)+1) := by
    rw [Ehi k]
    have r0 := R k (by omega)
    have r1 := R (k+1) (by omega)
    push_cast at r1
    linear_combination -(c*r0) - ((k : K)+3)*r1
  let L := g/c^2
  have Lnz : L ≠ 0 := div_ne_zero gnz (pow_ne_zero _ cnz)
  have Lmul : L*c^2 = g := div_mul_cancel₀ _ (pow_ne_zero _ cnz)
  have dL : L*μ*c = d := by
    apply mul_right_cancel₀ cnz
    linear_combination μ*Lmul - cd
  have h3E (k : ℕ) (hk : k < 7) :
      J.h 3 k = (s-L*μ)*impulse k + e*shift f k + L*E k := by
    rw [h3 k hk]
    dsimp only [E]
    linear_combination -(shift impulse k : K)*dL - shift (shift f) k*Lmul

  -- The fifth jet can gain only a linear term or a shifted exponential.
  let u := J.B 4 1
  let w := J.B 4 3*L
  let v0 := J.B 4 2*b + J.B 4 3*e
  let d0 := J.B 4 0 - J.B 4 1*δ + J.B 4 2*r + J.B 4 3*(s-L*μ)
  let v := v0/c^2
  let t := J.h 4 0 - v*μ
  let D := d0-v*μ*c
  let x := J.x 4
  let gain := J.u 4
  have row4diff (k : ℕ) (hk : k < 6) :
      ((k+1 : ℕ) : K)*J.h 4 (k+1)=x*J.h 4 k+gain*J.h 1 k :=
    J.derivative 4 (by decide) (by decide) k hk
  have vm : v*c^2 = v0 := div_mul_cancel₀ _ (pow_ne_zero _ cnz)
  have h4R (k : ℕ) (hk : k < 7) :
      J.h 4 k = J.h 4 0*impulse k + d0*shift impulse k + u*shift f k +
        v0*shift (shift f) k + w*shift E k := by
    cases k with
    | zero => simp [impulse]
    | succ k =>
      rw [J.causal4 (k := k) (by omega),J.first k (by omega),h1 k,h2 k (by omega),h3E k (by omega)]
      simp only [shift_succ, impulse_pos (Nat.zero_lt_succ k), mul_zero, zero_add]
      dsimp only [d0,u,v0,w]
      ring
  have h4 (k : ℕ) (hk : k < 7) :
      J.h 4 k = t*impulse k + D*shift impulse k + u*shift f k + v*E k + w*shift E k := by
    rw [h4R k hk]
    dsimp only [E,t,D]
    linear_combination -(shift (shift f) k : K)*vm
  have h4hi (k : ℕ) (hk : k ≤ 4) :
      J.h 4 ((k+1)+1) = u*f (k+1)+v*E ((k+1)+1)+w*E (k+1) := by
    rw [h4 ((k+1)+1) (by omega)]
    simp only [shift_succ, impulse_pos (show 0 < (k+1)+1 by omega),
      impulse_pos (show 0 < k+1 by omega),mul_zero,zero_add]
  have cread (n : ℕ) (hn : n ≤ 3) :
      cubic (-c*(u+gain)) ((c-x)*u) (c*(c-x)*v+c*w) ((c-x)*w) ((n : K)+2) = 0 := by
    let k : K := (n : K)+2
    have rf : (k+2)*f ((n+1)+1)=c*f (n+1) := by
      have h := R (n+1) (by omega)
      push_cast at h
      dsimp only [k]
      linear_combination h
    have re : (k+1)*E (((n+1)+1)+1)=c*E ((n+1)+1) := by
      have h := Ed ((n+1)+1) (by omega)
      push_cast at h
      dsimp only [k]
      linear_combination h
    have rp : k*E ((n+1)+1)=c*E (n+1) := by
      have h := Ed (n+1) (by omega)
      push_cast at h
      dsimp only [k]
      linear_combination h
    have rm : E ((n+1)+1) = (k+1)*(k+2)*f ((n+1)+1) := by
      dsimp only [k]
      linear_combination (Em n hn)
    have rd : (k+1)*(u*f ((n+1)+1)+v*E (((n+1)+1)+1)+w*E ((n+1)+1)) =
        x*(u*f (n+1)+v*E ((n+1)+1)+w*E (n+1))+gain*f ((n+1)+1) := by
      have h := row4diff ((n+1)+1) (by omega)
      rw [h4hi (n+1) (by omega),h4hi n (by omega),h1pos ((n+1)+1) (by omega)] at h
      push_cast at h
      dsimp only [k]
      linear_combination h
    exact (mul_eq_zero.mp (clearCubic rf re rp rm rd)).resolve_right (fnz _ (by omega) (by omega))
  obtain ⟨C0,C1,C2,C3⟩ := cubicZero two six
    (a := -c*(u+gain)) (b := (c-x)*u) (d := c*(c-x)*v + c*w) (e := (c-x)*w)
    (by simpa using cread 0 (by decide))
    (by have z := cread 1 (by decide); norm_num at z ⊢; exact z)
    (by have z := cread 2 (by decide); norm_num at z ⊢; exact z)
    (by have z := cread 3 (by decide); norm_num at z ⊢; exact z)
  have neg₀ : -c ≠ 0 := neg_ne_zero.mpr cnz
  have gu : gain = -u := by
    have h := (mul_eq_zero.mp C0).resolve_left neg₀
    linear_combination h
  have w0 : w = 0 := by
    by_cases xx : x = c
    · have e0 : c*w = 0 := by simpa [xx] using C2
      exact (mul_eq_zero.mp e0).resolve_left cnz
    · exact (mul_eq_zero.mp C3).resolve_left (sub_ne_zero.mpr (Ne.symm xx))
  have one4 : J.h 4 1 = D+u*f 0+v*E 1 := by
    simpa [impulse,w0] using h4 1 (by decide)
  have Two4 : J.h 4 2 = u*f 1+v*E 2 := by
    simpa [w0] using h4hi 0 (by decide)
  have D0 : D = 0 := by
    by_cases xx : x = c
    · have rd : (2 : K)*(u*f 1+v*E 2)=c*(D+u*f 0+v*E 1)-u*f 1 := by
        simpa [one4,Two4,h1pos 1 (by decide),xx,gu,sub_eq_add_neg,neg_mul] using
          row4diff 1 (by decide)
      have R0 : (3 : K)*f 1 = c*f 0 := by simpa using R 0 (by decide)
      have Er1 : (2 : K)*E 2 = c*E 1 := by
        have h := Ed 1 (by decide)
        norm_num at h
        exact h
      have z : c*D = 0 := by linear_combination -rd + u*R0 + v*Er1
      exact (mul_eq_zero.mp z).resolve_left cnz
    · have cx : c-x ≠ 0 := sub_ne_zero.mpr (Ne.symm xx)
      have u0 := (mul_eq_zero.mp C1).resolve_left cx
      have cv : c*(c-x)*v = 0 := by simpa [w0] using C2
      have vv := (mul_eq_zero.mp cv).resolve_left (mul_ne_zero cnz cx)
      have g0 : gain = 0 := by simpa [u0] using gu
      have ee : 0 = x*D := by
        simpa [one4,Two4,u0,vv,g0] using row4diff 1 (by decide)
      by_cases xz : x=0
      · simpa [one4,u0,vv,xz,g0] using row4diff 0 (by decide)
      · exact (mul_eq_zero.mp ee.symm).resolve_left xz
  let a := v/L
  let b' := (u-a*e)/b
  have am : a*L = v := div_mul_cancel₀ _ Lnz
  have bm : b'*b = u-a*e := div_mul_cancel₀ _ bnz
  apply J.no4 (t-a*(s-L*μ)-b'*r) b' a
  intro k hk
  rw [h4 k hk,h2 k hk,h3E k hk]
  simp only [D0,w0,zero_mul,add_zero]
  linear_combination -(shift f k : K)*bm - E k*am

#print axioms Packet.impossible

end RKResearch.SevenJets
