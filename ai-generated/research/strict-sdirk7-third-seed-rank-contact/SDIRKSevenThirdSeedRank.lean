module
public import SDIRKSevenAAKappaZero
public import SDIRKSevenArithmeticProfile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Module
open scoped Matrix BigOperators

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {z : K}

/-- Integral homogeneous Bézout identity for the adjacent paid
Legendre columns. The physical clock need not be separated from
any other site. -/
theorem leg34_has_nonzero_component (z : K) (zn : z≠0) (A : Matrix (Fin 8) (Fin 8) K)
    (i : Fin 8) : leg3 z A i≠0 ∨ leg4 z A i≠0 := by
  by_contra! h
  let x := clock z A i
  have b :
      (420*x^3-630*z*x^2+260*z^2*x-25*z^3)*leg3 z A i +
      (-120*x^2+120*z*x-22*z^2)*leg4 z A i = 3*z^6 := by
    change (420*x^3-630*z*x^2+260*z^2*x-25*z^3)*
      (20*x^3-30*z*x^2+12*z^2*x-z^3) +
      (-120*x^2+120*z*x-22*z^2)*
      (70*x^4-140*z*x^3+90*z^2*x^2-20*z^3*x+z^4)=3*z^6
    ring
  rw [h.1,h.2,mul_zero,mul_zero,zero_add] at b
  exact (pow_ne_zero 6 zn) ((mul_eq_zero.mp b.symm).resolve_left (by norm_num))

omit [CharZero K] in
lemma clockSignal_at (q : Fin 3 → K) (i : Fin 8) :
    clockSignal z A q i=seed z A i*∑ j : Fin 3,(clock z A i)^j.val*q j := by
  rw [clockSignal_apply,Finset.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply,smul_eq_mul,clockSeed]
  ring

/-- One literal zero seed anchors a row functional of rank one on the
paid space. Any three distinct live reads make its kernel exactly the
three clock-signal columns. The paid square therefore identifies one
common quadratic on *all* nonzero actual seed coordinates. -/
theorem actual_common_quadratic_of_zero_seed (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hn : ∀ i,A i i≠0) (hb : ∀ i,b i≠0)
    (zn : z≠0) {zeroSite : Fin 8} (gz : seed z A zeroSite=0)
    (p : Fin 3 → Fin 8) (distinct : Function.Injective (bankClock z A p))
    (reads : ∀ i,seed z A (p i)≠0) :
    ∃ q : Fin 3 → K, ∀ i, seed z A i≠0 →
      seed z A i=∑ j : Fin 3, (clock z A i)^j.val*q j := by
  let V := paidSpace A b
  let S : (Fin 3 → K) →ₗ[K] V :=
    (clockSignal z A).codRestrict V (fun q => by
      rw [clockSignal_apply]
      exact V.sum_mem fun j _ => V.smul_mem _ (clockSeed_mem ho z j))
  let e : V →ₗ[K] K := (LinearMap.proj zeroSite).comp V.subtype
  have si : Function.Injective S := by
    intro q r eq
    have a := congrArg (fun x : V => trace z A p distinct (x : Fin 8 → K)) eq
    change trace z A p distinct (clockSignal z A q)=
      trace z A p distinct (clockSignal z A r) at a
    simpa only [trace_signal p distinct reads] using a
  have sr : finrank K S.range=3 := by
    rw [LinearMap.finrank_range_of_inj si,Module.finrank_fin_fun]
  have es : S.range ≤ LinearMap.ker e := by
    rintro _ ⟨q,rfl⟩
    rw [LinearMap.mem_ker]
    change clockSignal z A q zeroSite=0
    rw [clockSignal_at,gz,zero_mul]
  have ez : ∃ x : V,e x≠0 := by
    rcases leg34_has_nonzero_component z zn A zeroSite with h|h
    · exact ⟨⟨leg3 z A,leg3_mem ho z⟩,h⟩
    · exact ⟨⟨leg4 z A,leg4_mem ho z⟩,h⟩
  obtain ⟨t,ht⟩ := ez
  have eSurj : Function.Surjective e := by
    intro x
    refine ⟨(x*(e t)⁻¹) • t,?_⟩
    rw [map_smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ ht,mul_one]
  have er : finrank K e.range=1 := by
    rw [LinearMap.range_eq_top.mpr eSurj,finrank_top,Module.finrank_self]
  have ev := LinearMap.finrank_range_add_finrank_ker e
  have pv : finrank K V≤4 := paidSpace_rank_le ho ha hn hb
  have eq : S.range=LinearMap.ker e :=
    Submodule.eq_of_le_of_finrank_le es (by omega)
  let w : V := ⟨seedSquare z A,seedSquare_mem ho z⟩
  have wk : w∈LinearMap.ker e := by
    rw [LinearMap.mem_ker]
    change seed z A zeroSite*seed z A zeroSite=0
    rw [gz,zero_mul]
  rw [← eq] at wk
  obtain ⟨q,hq⟩ := wk
  refine ⟨q,?_⟩
  intro i gi
  have v := congrArg (fun x : V => (x : Fin 8 → K) i) hq
  change clockSignal z A q i=seed z A i*seed z A i at v
  rw [clockSignal_at] at v
  exact (mul_left_cancel₀ gi v).symm

/-- This is the literal pure third-stage polynomial in A chronology. -/
def thirdSeedCubic (u : K) : K := 4*u^3-12*u^2+3*u+2

omit [CharZero K] in
/-- The tap equation and the true third seed suffice; no division by
the tap, its normalizer, or a proposed interpolation pivot. -/
theorem ArithmeticRead.third_zero_cubic {u r : K} {g : Fin 3 → K}
    (read : ArithmeticRead u r g) (kn : arithmeticKappa u≠0) (g2 : g 2=0) :
    thirdSeedCubic u=0 := by
  have t := read.tapLaw
  have p := read.seed2
  rw [g2] at p
  have e : arithmeticKappa u*thirdSeedCubic u=0 := by
    unfold arithmeticD arithmeticKappa thirdSeedCubic at *
    linear_combination (-2+u+4*u^2-u^3)*p+2*u*t
  exact (mul_eq_zero.mp e).resolve_left kn

#print axioms actual_common_quadratic_of_zero_seed
#print axioms ArithmeticRead.third_zero_cubic

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
