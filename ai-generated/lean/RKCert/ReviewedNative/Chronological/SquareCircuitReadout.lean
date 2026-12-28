module

public import RKCert.ReviewedNative.Chronological.SquareCircuitPolynomial
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! Injectivity of the square-circuit readout. This is purely algebraic:
normal ordering recovers the differentiated evaluation moments, distinct
sites separate them, and multiplicity bounds the degree. -/

namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def sumJet (d : ℕ) (S : Finset K) : K[X] →ₗ[K] K :=
  ∑ x ∈ S, (Polynomial.leval x).comp ((derivative : Module.End K K[X])^d)

omit [CharZero K] in
theorem sumJet_apply (d : ℕ) (S : Finset K) (P : K[X]) :
    sumJet d S P = ∑ x ∈ S, jet d x P := by
  simp only [sumJet, LinearMap.sum_apply, LinearMap.comp_apply, leval_apply,
    Module.End.pow_apply, jet]

/-- The weighted jet functional. The unweighted circuit is its specialization
at unit weights; all separation arguments use only nonvanishing weights. -/
def weightedJet (d : ℕ) (S : Finset K) (w : K→K) : K[X] →ₗ[K] K :=
  ∑ x ∈ S, w x • (Polynomial.leval x).comp ((derivative : Module.End K K[X])^d)

omit [CharZero K] in
theorem weightedJet_apply (d : ℕ) (S : Finset K) (w : K→K) (P : K[X]) :
    weightedJet d S w P = ∑ x ∈ S, w x*jet d x P := by
  simp [weightedJet,LinearMap.sum_apply,LinearMap.comp_apply,Module.End.pow_apply,jet]

omit [CharZero K] in
theorem weightedJet_one (d : ℕ) (S : Finset K) : weightedJet d S (fun _=>1)=sumJet d S := by
  simp [weightedJet,sumJet]

theorem weightedJet_shifted (d m n : ℕ) (S : Finset K) (w : K→K) (P : K[X]) (hn : n≤d) :
    weightedJet d S w ((shiftedClock d)^[m] ((primitive^[n]) P)) =
      ∑ x ∈ S, x^m*(w x*jet (d-n) x P) := by
  rw [weightedJet_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [jet_shifted_clock_iterate,jet_primitive_iterate d n hn]
  ring

theorem weightedJet_shifted_zero {d m n : ℕ} {S : Finset K} {w : K→K} {P : K[X]}
    (hm : m<d) (hn : n≤d)
    (zero : ∀ s r, s<d → s+r≤2*d-1 →
      weightedJet d S w (X^s * ((primitive^[r]) P))=0) :
    (∑ x ∈ S, x^m*(w x*jet (d-n) x P))=0 := by
  rw [← weightedJet_shifted d m n S w P hn,shiftedClock_normal,map_sum]
  apply Finset.sum_eq_zero
  intro r hr
  have hr' := Finset.mem_range.mp hr
  rw [map_smul,normalTerm,←Function.iterate_add_apply,
    zero (m-r) (r+n) (by omega) (by omega),smul_zero]

/-- Each low-degree clock moment of the differentiated data is a
normal-ordered Volterra moment combination. -/
theorem sumJet_shifted (d m n : ℕ) (S : Finset K) (P : K[X]) (hn : n ≤ d) :
    sumJet d S ((shiftedClock d)^[m] ((primitive^[n]) P)) =
      ∑ x ∈ S, x^m * jet (d-n) x P := by
  simpa only [weightedJet_one,one_mul] using weightedJet_shifted d m n S (fun _=>1) P hn

theorem sumJet_shifted_zero {d m n : ℕ} {S : Finset K} {P : K[X]}
    (hm : m < d) (hn : n ≤ d)
    (zero : ∀ s r, s < d → s+r ≤ 2*d-1 →
      sumJet d S (X^s * ((primitive^[r]) P)) = 0) :
    (∑ x ∈ S, x^m * jet (d-n) x P) = 0 := by
  have hz := weightedJet_shifted_zero (S:=S) (P:=P) (w:=fun _=> (1:K)) hm hn (by simpa only [weightedJet_one] using zero)
  simpa only [one_mul] using hz

omit [CharZero K] in
/-- Powers of degree below the number of distinct sites separate
arbitrary scalar data on those sites. This proof does not require any
external Vandermonde implementation. -/
theorem power_moment_separate (S : Finset K) (v : K → K)
    (zero : ∀ m < S.card, (∑ x ∈ S, x^m * v x) = 0) :
    ∀ x ∈ S, v x = 0 := by
  classical
  intro x hx
  let P : K[X] := ∏ y ∈ S.erase x, (X-C y)
  have deg : P.natDegree < S.card := by
    dsimp [P]
    rw [natDegree_prod_of_monic _ _ (fun y _ => monic_X_sub_C y)]
    simp only [natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem hx]
    have hp := Finset.card_pos.mpr ⟨x,hx⟩
    simp only [Nat.cast_id]
    omega
  have all : (∑ y ∈ S, P.eval y * v y) = 0 := by
    simp only [eval_eq_sum_range, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro m hm
    have hm' := Finset.mem_range.mp hm
    simp_rw [mul_assoc, ← Finset.mul_sum, zero m (by omega), mul_zero]
  have single : (∑ y ∈ S, P.eval y * v y) = P.eval x * v x := by
    apply Finset.sum_eq_single x
    · intro y hy hne
      have hmem : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hne,hy⟩
      have hz : P.eval y = 0 := by
        simp only [P, eval_prod, eval_sub, eval_X, eval_C]
        exact Finset.prod_eq_zero hmem (sub_self y)
      rw [hz, zero_mul]
    · exact fun h => (h hx).elim
  have nx : P.eval x ≠ 0 := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro y hy
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm
  exact (mul_eq_zero.mp (single.symm.trans all)).resolve_left nx

theorem jets_zero_poly (S : Finset K) (D : ℕ) (P : K[X])
    (zero : ∀ x ∈ S, ∀ m ≤ D, jet m x P = 0)
    (degree : P.natDegree < S.card*(D+1)) : P = 0 := by
  by_contra hn
  classical
  let f : K → K[X] := fun x => (X-C x)^(D+1)
  have hdvd : (∏ x ∈ S, f x) ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      exact (pairwise_coprime_X_sub_C (s:=fun x : K => x) Function.injective_id hxy).pow
    · intro x hx
      have hmult := lt_rootMultiplicity_of_isRoot_iterate_derivative hn
        (fun m hm => zero x hx m hm)
      exact (pow_dvd_pow _ (by omega : D+1 ≤ P.rootMultiplicity x)).trans
        (pow_rootMultiplicity_dvd P x)
  have hdeg := natDegree_le_of_dvd hdvd hn
  have heq : (∏ x ∈ S, f x).natDegree = S.card*(D+1) := by
    rw [natDegree_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow _)]
    simp [f, natDegree_pow, mul_comm]
  rw [heq] at hdeg
  omega

/-- The terminal moment rectangle separates polynomials of degree below
d(d+1), as soon as the d sites are distinct. -/
theorem weighted_normal_moments_separate (S : Finset K) {d : ℕ} (hcard : S.card=d)
    (w : K→K) (hw : ∀ x∈S,w x≠0)
    (P : K[X]) (degree : P.natDegree < d*(d+1))
    (zero : ∀ s r, s<d → s+r≤2*d-1 →
      weightedJet d S w (X^s*((primitive^[r]) P))=0) : P=0 := by
  apply jets_zero_poly S d P _ (by simpa [hcard] using degree)
  intro x hx m hm
  have hel := power_moment_separate S (fun y=>w y*jet m y P)
    (fun k hk=>by
      have he := weightedJet_shifted_zero (d:=d) (m:=k) (n:=d-m)
        (by omega) (by omega) zero
      simpa only [show d-(d-m)=m by omega] using he) x hx
  exact (mul_eq_zero.mp hel).resolve_left (hw x hx)

theorem normal_moments_separate (S : Finset K) {d : ℕ} (hcard : S.card=d)
    (P : K[X]) (degree : P.natDegree < d*(d+1))
    (zero : ∀ s r, s < d → s+r ≤ 2*d-1 →
      sumJet d S (X^s * ((primitive^[r]) P)) = 0) :
    P = 0 := by
  exact weighted_normal_moments_separate S hcard (fun _=>1) (fun _ _=>one_ne_zero) P degree
    (by simpa only [weightedJet_one] using zero)

def momentMap (W : ℕ) (phi : K[X] →ₗ[K] K) (t s : ℕ) : K[X] →ₗ[K] K :=
  phi.comp ((LinearMap.mulLeft K (X^s : K[X])).comp
    ((primitive : Module.End K K[X])^(W-1-t)))

omit [CharZero K] in
@[simp] theorem momentMap_apply (W : ℕ) (phi : K[X] →ₗ[K] K) (t s : ℕ) (P : K[X]) :
    momentMap W phi t s P = moment W phi P t s := by
  simp only [momentMap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Module.End.pow_apply, moment]

/-- Mask out all invalid coordinates at the terminal grade. -/
def terminalMask (d W n : ℕ) : (Fin W → Fin d → K) →ₗ[K] (Fin W → Fin d → K) where
  toFun u t s := if n+s.val≤t.val then u t s else 0
  map_add' u v := by
    funext t s
    change (if n+s.val≤t.val then u t s+v t s else 0) =
      (if n+s.val≤t.val then u t s else 0)+(if n+s.val≤t.val then v t s else 0)
    split <;> simp
  map_smul' c u := by
    funext t s
    change (if n+s.val≤t.val then c*u t s else 0) =
      c*(if n+s.val≤t.val then u t s else 0)
    split <;> simp

def terminalRead (d W n L : ℕ) (phi : K[X] →ₗ[K] K) :
    degreeLT K L →ₗ[K] (Fin W → Fin d → K) :=
  (terminalMask d W n).comp
    ((LinearMap.pi (fun t : Fin W => LinearMap.pi (fun s : Fin d => momentMap W phi t s))).comp
      (degreeLT K L).subtype)

omit [CharZero K] in
@[simp] theorem terminalRead_apply (d W n L : ℕ) (phi : K[X] →ₗ[K] K)
    (P : degreeLT K L) (t : Fin W) (s : Fin d) :
    terminalRead d W n L phi P t s =
      if n+s.val≤t.val then moment W phi P.val t.val s.val else 0 := by
  simp [terminalRead, terminalMask]

theorem terminalRead_ker_of_separation {d W n L : ℕ} (phi : K[X] →ₗ[K] K)
    (window : W=n+2*d)
    (separate : ∀ P : K[X], P.natDegree<L →
      (∀ s r, s<d → s+r≤2*d-1 → phi (X^s*((primitive^[r]) P))=0) → P=0) :
    (terminalRead d W n L phi).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro P hp
  apply Subtype.ext
  change P.val = 0
  by_contra nz
  have hdeg := mem_degreeLT.mp P.prop
  rw [← natDegree_lt_iff_degree_lt nz] at hdeg
  apply nz
  apply separate P.val hdeg
  intro s r hs hr
  let t : Fin W := ⟨W-1-r, by omega⟩
  let j : Fin d := ⟨s,hs⟩
  have hp' := congrFun (congrFun hp t) j
  rw [terminalRead_apply, ite_eq_left (by dsimp [t,j]; omega)] at hp'
  change moment W phi P.val (W-1-r) s = 0 at hp'
  unfold moment at hp'
  rwa [show W-1-(W-1-r)=r by omega] at hp'

theorem terminalRead_ker {d W n L : ℕ} (S : Finset K) (hcard : S.card=d)
    (window : W=n+2*d) (degree : L ≤ d*(d+1)) :
    (terminalRead d W n L (sumJet d S)).ker = ⊥ :=
  terminalRead_ker_of_separation (sumJet d S) window
    (fun P hP=>normal_moments_separate S hcard P (hP.trans_le degree))

/-- A single linear decoder on the finite state space recovers every
eligible polynomial represented at the terminal grade. -/
theorem exists_terminal_decoder_of_ker {d W n L : ℕ} (phi : K[X] →ₗ[K] K)
    (hker : (terminalRead d W n L phi).ker=⊥) :
    ∃ D : (Fin W → Fin d → K) →ₗ[K] K[X],
      ∀ P : K[X], P.natDegree < L → ∀ u : Fin W → Fin d → K,
        Valid d W n (moment W phi) P (extendState u) → D u=P := by
  let E := terminalRead d W n L phi
  refine ⟨(degreeLT K L).subtype.comp (E.leftInverse.comp (terminalMask d W n)), ?_⟩
  intro P hp u valid
  let Q : degreeLT K L := ⟨P, mem_degreeLT.mpr ((degree_le_natDegree).trans_lt (by exact_mod_cast hp))⟩
  have hmatch : terminalMask d W n u=E Q := by
    funext t s
    rw [terminalRead_apply]
    change (if n+s.val≤t.val then u t s else 0) =
      (if n+s.val≤t.val then moment W phi P t.val s.val else 0)
    split
    · rename_i h
      have hv := valid t.val s.val t.isLt s.isLt h
      simpa [extendState, t.isLt, s.isLt] using hv
    · rfl
  simp only [LinearMap.comp_apply]
  rw [hmatch, LinearMap.leftInverse_apply_of_inj hker]
  rfl

theorem exists_terminal_decoder {d W n L : ℕ} (S : Finset K) (hcard : S.card=d)
    (window : W=n+2*d) (degree : L ≤ d*(d+1)) :
    ∃ D : (Fin W → Fin d → K) →ₗ[K] K[X],
      ∀ P : K[X], P.natDegree < L → ∀ u : Fin W → Fin d → K,
        Valid d W n (moment W (sumJet d S)) P (extendState u) → D u=P :=
  exists_terminal_decoder_of_ker (sumJet d S) (terminalRead_ker S hcard window degree)

/-- The input exposes the full initial moment matrix. -/
def inputMap (d W : ℕ) (phi : K[X] →ₗ[K] K) : K[X] →ₗ[K] (Fin W → Fin d → K) :=
  LinearMap.pi (fun t : Fin W => LinearMap.pi (fun s : Fin d => momentMap W phi t s))

omit [CharZero K] in
@[simp] theorem inputMap_apply (d W : ℕ) (phi : K[X] →ₗ[K] K) (P : K[X]) :
    inputMap d W phi P = restrictState d W (moment W phi P) := by
  funext t s
  simp [inputMap, restrictState]

/-- Exact implementation of the polynomial word model at width n+1
in d(n+2d) coordinates, before the diagonal change of basis. All the
site-dependent information is confined to Recovery. -/
theorem exists_square_state_circuit_of_ker {d W N L n : ℕ} (phi : K[X] →ₗ[K] K)
    (a : ℕ → ℕ → K) (q : ℕ → ℕ → ℕ → K)
    (rec : Recovery d L phi a q) (budget : N+W ≤ L+d+1)
    (hker : (terminalRead d W n (N+n) phi).ker=⊥) :
    ∃ D : (Fin W → Fin d → K) →ₗ[K] K[X],
      ∀ P : K[X], P.natDegree < N → ∀ bs : List Bool, bs.length≤n →
        D (finiteWord d W a q bs (inputMap d W phi P)) =
          modelWord primitive (fun P => X*P) bs P := by
  obtain ⟨D,hD⟩ := exists_terminal_decoder_of_ker phi hker
  refine ⟨D,?_⟩
  intro P hp bs hn
  let M := polynomialModel d W N L phi a q rec budget
  rw [inputMap_apply]
  exact M.finite_readout D (fun f u hf hv => hD f hf u hv) bs P
    (by simpa [M, polynomialModel] using hp) hn

theorem exists_square_state_circuit {d W N L n : ℕ} (S : Finset K) (hcard : S.card=d)
    (a : ℕ → ℕ → K) (q : ℕ → ℕ → ℕ → K)
    (rec : Recovery d L (sumJet d S) a q) (budget : N+W ≤ L+d+1)
    (window : W=n+2*d) (degree : N+n ≤ d*(d+1)) :
    ∃ D : (Fin W → Fin d → K) →ₗ[K] K[X],
      ∀ P : K[X], P.natDegree < N → ∀ bs : List Bool, bs.length≤n →
        D (finiteWord d W a q bs (inputMap d W (sumJet d S) P)) =
          modelWord primitive (fun P => X*P) bs P :=
  exists_square_state_circuit_of_ker (sumJet d S) a q rec budget
    (terminalRead_ker S hcard window degree)

end
end RKResearch.Certified.Graded.SquareCircuit
