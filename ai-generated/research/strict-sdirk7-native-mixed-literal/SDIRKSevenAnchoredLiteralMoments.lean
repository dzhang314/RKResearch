module
public import SDIRKSevenLiteralCardinals
public import SDIRKSevenActualTwoEndedPhases
public import RKCert.ReviewedNative.ReflectedPolynomialBudget
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Original HasOrder ingress into the mixed cardinal and seed models -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Polynomial
open RKResearch.Certified.SDIRKSeven.Anchored
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

/-- Uniform polynomial moments on [0,z], normalized on the constant
polynomial. This definition also makes sense at z=0. -/
def uniformMean (z : K) : K[X] →ₗ[K] K :=
  Polynomial.lsum fun j => LinearMap.mulLeft K (z^j / ((j+1:ℕ):K))

omit [CharZero K] in
@[simp] theorem uniformMean_X_pow (z : K) (j : ℕ) :
    uniformMean z ((X:K[X])^j) = z^j/((j+1:ℕ):K) := by
  rw [Polynomial.X_pow_eq_monomial,uniformMean,Polynomial.lsum_apply,Polynomial.sum_monomial_index]
  · simp
  · simp

/-- Scalar reflection of the ORIGINAL actual clocks, with no tableau
reversal. Index order is untouched in these moment lemmas. -/
def literalModelClock (rear : Bool) (z : K) (A : Matrix (Fin 8) (Fin 8) K) : Fin 8 → K :=
  fun i => z*(if rear then reflectedClock A i else nodes A i)

omit [CharZero K] in
@[simp] lemma literalModelClock_front (z : K) (A : Matrix (Fin 8) (Fin 8) K) (i : Fin 8) :
    literalModelClock false z A i=clock z A i := by rw [clock_scale]; rfl

omit [CharZero K] in
lemma literalModelClock_rear (z : K) (A : Matrix (Fin 8) (Fin 8) K) (i : Fin 8) :
    literalModelClock true z A i=z-clock z A i := by
  rw [clock_scale]
  change z*(1-nodes A i)=z-z*nodes A i
  ring

theorem actual_literal_uniform_power (ho : HasOrder 7 A b) (rear : Bool)
    (z : K) (j : ℕ) (hj : j<7) :
    (∑ i : Fin 8,b i*(literalModelClock rear z A i)^j)=uniformMean z ((X:K[X])^j) := by
  have dn : ((j+1:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have mass : (∑ i : Fin 8,b i*(if rear then reflectedClock A i else nodes A i)^j)
      =1/((j+1:ℕ):K) := by
    apply (eq_div_iff dn).mpr
    rw [mul_comm]
    cases rear
    · simpa [dotProduct,Pi.pow_apply,Nat.succ_eq_add_one,nodes] using
        ho.hasQuadratureOrder j (by omega)
    · simpa [reflectedProbe,row_apply,dotProduct] using reflected_power_mass ho j (by omega)
  rw [uniformMean_X_pow]
  calc
    _ = z^j * ∑ i : Fin 8,b i*(if rear then reflectedClock A i else nodes A i)^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [literalModelClock,mul_pow]
      ring
    _ = _ := by rw [mass]; ring

/-- Transparent seed scaling, so the two literal normalizers are chosen
later. No divide by an output weight is hidden in this interface. -/
def literalModelSeed (a : K) (A : Matrix (Fin 8) (Fin 8) K) : Fin 8 → K :=
  fun i => a*SDIRKSix.seed A i

omit [CharZero K] in
theorem actual_literal_seed_zero_power (ho : HasOrder 7 A b) (rear : Bool)
    (z a : K) (j : ℕ) (hj : j<5) :
    (∑ i : Fin 8,(b i*literalModelSeed a A i)*(literalModelClock rear z A i)^j)=0 := by
  have zero : (∑ i : Fin 8,b i*(if rear then reflectedClock A i else nodes A i)^j*
      SDIRKSix.seed A i)=0 := by
    cases rear
    · have e := LinearMap.mem_ker.mp (probe_zeroSpace ho (by omega : j+2+1≤7)
        (SDIRKSix.seed_zero A))
      simpa [probe,row_apply,dotProduct] using e
    · simpa [reflectedProbe,row_apply,dotProduct] using reflectedProbe_zeroSpace ho 0 j (SDIRKSix.seed_zero A) (by omega)
  calc
    _ = (a*z^j)*∑ i : Fin 8,b i*(if rear then reflectedClock A i else nodes A i)^j*
          SDIRKSix.seed A i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [literalModelSeed,literalModelClock,mul_pow]
      ring
    _ = _ := by rw [zero,mul_zero]

/-- Original ordinary order pays both actual cardinal identities. The
only distinctness premise concerns the eight true label coordinates and
is needed solely for the quadratic seed numerator. -/
theorem actual_literal_cardinal_moments (ho : HasOrder 7 A b)
    (rear : Bool) (z a : K) (distinct : Function.Injective (literalModelClock rear z A)) :
    let x := literalModelClock rear z A
    let g := literalModelSeed a A
    ∃ lam : K, ∃ p : K[X], p.degree<3 ∧
      (∀ i, b i*cardinalDen x i=uniformMean z (cardinalPoly x i)+lam) ∧
      (∀ i, p.eval (x i)=(b i*g i)*cardinalDen x i) := by
  intro x g
  have paid := literal_degree_six_of_powers x b (uniformMean z)
    (actual_literal_uniform_power ho rear z)
  obtain ⟨lam,hlam⟩ := literal_common_quadrature_moment x b (uniformMean z) paid
  obtain ⟨p,hp,hread⟩ := literal_quadratic_seed_numerator x (fun i => b i*g i) distinct
    (actual_literal_seed_zero_power ho rear z a)
  exact ⟨lam,p,hp,hlam,hread⟩

omit [CharZero K] in
theorem rearQuad_eq_literal_seed (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (g7 : SDIRKSix.seed A 7≠0) (i : Fin 3) :
    rearQuad γ A b i=literalModelSeed (SDIRKSix.seed A 7)⁻¹ A (rearStage i) := by
  rw [actual_rearQuad_eq_seed ho ha hd hγ g7 i]
  change (seed γ⁻¹ A (rearStage 0))⁻¹ * seed γ⁻¹ A (rearStage i) =
    (SDIRKSix.seed A 7)⁻¹ * SDIRKSix.seed A (rearStage i)
  rw [show rearStage (0:Fin 3)=7 by decide,seed_scale]
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp [hγ,g7]

/-- The actual rear arithmetic bank in physical order: normalizer,
spacing, clocks and seed profile, with no assumption on middle weights
or on the alleged order of a reversed tableau. -/
theorem actual_literal_arithmetic_rear (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (visible : weightedSeed A b≠0)
    (tap : rearNearTap γ A b≠0) :
    let v := rearFirstGap γ A
    v≠0 ∧ arithmeticH v 1≠0 ∧ SDIRKSix.seed A 7≠0 ∧
    ∀ i : Fin 3, let j := rearStage i
      literalModelClock true γ⁻¹ A j=1+(i.val:K)*v ∧
      literalModelSeed (SDIRKSix.seed A 7)⁻¹ A j =
        arithmeticH v (literalModelClock true γ⁻¹ A j)/arithmeticH v 1 := by
  intro v
  have g7 := (terminal_seed_formula ho ha hd hγ).1 visible
  have b5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  have phase := (actual_rear_phase ho ha hd hγ b5).resolve_left (fun h => tap h.tapZero)
  have vn := (actual_rear_local_reads ho ha hd hγ b5).first_ne
  refine ⟨vn,phase.read.normalizer_ne_zero vn,g7,?_⟩
  intro i j
  have y : literalModelClock true γ⁻¹ A j=1+(i.val:K)*v := by
    rw [literalModelClock_rear,actual_rear_arithmetic_clocks_of_tap ho ha hd hγ b5 tap i]
    ring
  refine ⟨y,?_⟩
  rw [y,←phase.read.seed_eq vn i]
  exact (rearQuad_eq_literal_seed ho ha hd hγ g7 i).symm

/-- The actual front arithmetic profile, independent of any weight or
rear phase. Its normalized model uses the literal unreflected clocks. -/
theorem actual_literal_arithmetic_front (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (tap : frontNearTap γ A≠0) :
    let v := frontFirstGap γ A
    v≠0 ∧ arithmeticH v 1≠0 ∧
    ∀ i : Fin 3, let j := frontStage i
      literalModelClock false γ⁻¹ A j=1+(i.val:K)*v ∧
      seed γ⁻¹ A j=arithmeticH v (literalModelClock false γ⁻¹ A j)/arithmeticH v 1 := by
  intro v
  have phase := (actual_front_phase ho ha hd hγ).resolve_left (fun h => tap h.tapZero)
  have vn := (actual_front_local_reads ho ha hd hγ).first_ne
  refine ⟨vn,phase.read.normalizer_ne_zero vn,?_⟩
  intro i j
  have x := actual_front_arithmetic_clocks_of_tap ho ha hd hγ tap i
  rw [literalModelClock_front]
  change clock γ⁻¹ A (frontStage i)=localClock v i at x
  have eq : clock γ⁻¹ A j=1+(i.val:K)*v := x
  exact ⟨eq,eq.symm ▸ phase.read.seed_eq vn i⟩

omit [CharZero K] in
/-- The zero front tap yields the literal head P₂+t pair and its shared
seed read. This does not prematurely assume that t is nonzero. -/
theorem actual_literal_zero_front (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (tap : A 2 1=0) :
    let u := frontFirstGap γ A
    let x := literalModelClock false γ⁻¹ A
    let g := seed γ⁻¹ A
    let t := (1+u)*(3-u)-2
    x 0=1 ∧ x 1=1+u ∧ x 2=3-u ∧ g 0=1 ∧ g 1=t ∧ g 2=t := by
  intro u x g t
  have nt : frontNearTap γ A=0 := by simp [frontNearTap,tap]
  have phase := (actual_front_phase ho ha hd hγ).resolve_right (fun h => h.tapLive nt)
  have y₂ : clock γ⁻¹ A 2=3-u := by
    rw [front_bank_clock₂ hγ,phase.third]
    unfold u
    ring
  have k : arithmeticKappa u=t := by unfold arithmeticKappa t; ring
  refine ⟨?_,?_,?_,phase.seed0,phase.seed1.trans k,phase.seed2.trans k⟩
  · exact (literalModelClock_front γ⁻¹ A 0).trans (front_bank_clock₀ ha hd hγ)
  · exact (literalModelClock_front γ⁻¹ A 1).trans (front_bank_clock₁ ha hd hγ)
  · exact (literalModelClock_front γ⁻¹ A 2).trans y₂

omit [CharZero K] in
/-- When the zero bank is physically at the rear, just reflect the
scalar clocks and normalize the original seed by its true terminal read. -/
theorem actual_literal_zero_rear (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (vis : weightedSeed A b≠0) (tap : A 6 5=0) :
    let u := rearFirstGap γ A
    let x := literalModelClock true γ⁻¹ A
    let g := literalModelSeed (SDIRKSix.seed A 7)⁻¹ A
    let t := (1+u)*(3-u)-2
    x 7=1 ∧ x 6=1+u ∧ x 5=3-u ∧ g 7=1 ∧ g 6=t ∧ g 5=t := by
  intro u x g t
  have g7 := (terminal_seed_formula ho ha hd hγ).1 vis
  have b5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  have nt : rearNearTap γ A b=0 := by simp [rearNearTap,tap]
  have phase := (actual_rear_phase ho ha hd hγ b5).resolve_right (fun h => h.tapLive nt)
  have y₂ : γ⁻¹*reflectedClock A 5=3-u := by
    rw [rear_bank_clock₂ ho ha hd hγ,phase.third]
    unfold u
    ring
  have k : arithmeticKappa u=t := by unfold arithmeticKappa t; ring
  refine ⟨rear_bank_clock₀ ho ha hd hγ,rear_bank_clock₁ ho ha hd hγ,y₂,?_,?_,?_⟩
  · exact (rearQuad_eq_literal_seed ho ha hd hγ g7 0).symm.trans phase.seed0
  · exact (rearQuad_eq_literal_seed ho ha hd hγ g7 1).symm.trans (phase.seed1.trans k)
  · exact (rearQuad_eq_literal_seed ho ha hd hγ g7 2).symm.trans (phase.seed2.trans k)

#print axioms actual_literal_uniform_power
#print axioms actual_literal_seed_zero_power
#print axioms actual_literal_cardinal_moments
#print axioms actual_literal_arithmetic_rear
#print axioms actual_literal_arithmetic_front
#print axioms actual_literal_zero_front
#print axioms actual_literal_zero_rear

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
