module
public import RKCert.ReviewedNative.IntegerNewtonResidue
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.RingTheory.ZMod
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
namespace RKResearch.Certified.IntegerNewtonZModWidth
open RKResearch FiniteRootedTree PrefixRowModule FiniteFieldPrefixCodes SignatureHeightModel
open IntegerNewtonTree IntegerNewtonUniversal IntegerNewtonQuotient IntegerNewtonResidue
open DiagonalResidueRank ResidueOptimalWidth SemilocalUniversalWidth Module
open scoped Matrix Classical BigOperators FiniteRootedTree
noncomputable section

abbrev PrimeDiv (n : ℕ) := {l : ℕ // l∈n.primeFactors}

instance (n : ℕ) : Fintype (PrimeDiv n) := by unfold PrimeDiv; infer_instance

theorem prime_of_pd {n : ℕ} (l : PrimeDiv n) : l.val.Prime :=
  (Nat.mem_primeFactors.mp l.property).1

theorem dvd_of_pd {n : ℕ} (l : PrimeDiv n) : l.val∣n :=
  (Nat.mem_primeFactors.mp l.property).2.1

abbrev primeIdeal (n : ℕ) (l : PrimeDiv n) : Ideal (ZMod n) :=
  RingHom.ker (ZMod.castHom (dvd_of_pd l) (ZMod l.val))

theorem primeIdeal_maximal {n : ℕ} (l : PrimeDiv n) : (primeIdeal n l).IsMaximal := by
  letI : Fact l.val.Prime := ⟨prime_of_pd l⟩
  exact RingHom.ker_isMaximal_of_surjective _ (ZMod.castHom_surjective (dvd_of_pd l))

theorem int_surj (n : ℕ) : Function.Surjective (Int.castRingHom (ZMod n)) :=
  fun x=>⟨ZMod.cast x,ZMod.intCast_zmod_cast x⟩

theorem comap_primeIdeal {n : ℕ} (l : PrimeDiv n) :
    (primeIdeal n l).comap (Int.castRingHom (ZMod n)) = Ideal.span {(l.val:ℤ)} := by
  ext z
  change ZMod.castHom (dvd_of_pd l) (ZMod l.val) ((z:ℤ):ZMod n)=0 ↔ _
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Ideal.mem_span_singleton]

theorem primeIdeal_injective (n : ℕ) : Function.Injective (primeIdeal n) := by
  intro a b h
  apply Subtype.ext
  have he := congrArg (Ideal.comap (Int.castRingHom (ZMod n))) h
  rw [comap_primeIdeal a,comap_primeIdeal b] at he
  have hb : (b.val:ℤ)∈Ideal.span ({(a.val:ℤ)}:Set ℤ) := he ▸ Ideal.subset_span (by simp)
  have ha : a.val∣b.val := by
    exact_mod_cast (Ideal.mem_span_singleton.mp hb)
  exact ((Nat.dvd_prime (prime_of_pd b)).mp ha).resolve_left (prime_of_pd a).ne_one

theorem primeIdeal_all {n : ℕ} (hn : n≠0) (J : Ideal (ZMod n)) [J.IsMaximal] :
    ∃ l : PrimeDiv n,primeIdeal n l=J := by
  let I := J.comap (Int.castRingHom (ZMod n))
  have hI : I.IsPrime := by
    first | exact Ideal.comap_isPrime _ J | exact Ideal.comap_isPrime J _
  have hnI : (n:ℤ)∈I := by
    change ((n:ℤ):ZMod n)∈J
    simp
  rcases Ideal.isPrime_int_iff.mp hI with hbot|⟨l,hl,hspan⟩
  · rw [hbot,Submodule.mem_bot] at hnI
    exact (hn (Int.ofNat_eq_zero.mp hnI)).elim
  · have hd : l∣n := by
      rw [hspan,Ideal.mem_span_singleton] at hnI
      exact_mod_cast hnI
    let a : PrimeDiv n := ⟨l,Nat.mem_primeFactors.mpr ⟨hl,hd,hn⟩⟩
    refine ⟨a,Ideal.comap_injective_of_surjective _ (int_surj n) ?_⟩
    rw [comap_primeIdeal a]
    exact hspan.symm

/-- A principal coefficient survives at a prime precisely when it
is nonzero modulo the full prime-power part of the modulus. -/
theorem ann_at_prime_iff {n : ℕ} (hn : n≠0) (l : PrimeDiv n) (z : ℤ) :
    (∀ x : ZMod n,x*(z:ZMod n)=0→x∈primeIdeal n l) ↔
      (z : ZMod (l.val^(n.factorization l.val)))≠0 := by
  have hp := prime_of_pd l
  letI : NeZero n := ⟨hn⟩
  have hd := dvd_of_pd l
  let e := n.factorization l.val
  let m := l.val^e
  have he : 0<e := hp.factorization_pos_of_dvd hn hd
  have hm : m∣n := Nat.ordProj_dvd n l.val
  constructor
  · intro h hz
    let k := n/m
    have hmk : m*k=n := Nat.mul_div_cancel' hm
    have hx : (k:ZMod n)*(z:ZMod n)=0 := by
      obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z m).mp hz
      rw [hb]
      push_cast
      rw [←mul_assoc, mul_comm (k:ZMod n),←Nat.cast_mul,hmk,ZMod.natCast_self,zero_mul]
    have hc := h (k:ZMod n) hx
    change ZMod.castHom hd (ZMod l.val) (k:ZMod n)=0 at hc
    rw [map_natCast,ZMod.natCast_eq_zero_iff] at hc
    exact Nat.not_dvd_ordCompl hp hn hc
  · intro hz x hx
    obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective x
    by_contra hnmem
    change ¬ZMod.castHom hd (ZMod l.val) (k:ZMod n)=0 at hnmem
    rw [map_natCast,ZMod.natCast_eq_zero_iff] at hnmem
    have hu : IsUnit (k:ZMod m) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr hnmem
    have hx' := congrArg (ZMod.castHom hm (ZMod m)) hx
    simp only [map_mul,map_natCast,map_intCast,map_zero] at hx'
    exact hz (hu.mul_right_inj.mp (show (k:ZMod m)*(z:ZMod m)=(k:ZMod m)*0 by simpa using hx'))

variable (p : ℕ)
local notation "T" => T' p
local instance : Fintype T := Fintype.ofFinite _

/-- Tree count in the intrinsic residue at the prime l. -/
def primeCount (n : ℕ) (l : PrimeDiv n) : ℕ :=
  Nat.card {i : T // (symmetry p i).natAbs.factorization l.val < n.factorization l.val}

/-- Exact maximum of the prime-power tree counts. -/
def valuationWidth (n : ℕ) : ℕ :=
  Finset.univ.sup (primeCount p n)

theorem primeCount_eq_rank {n : ℕ} (hn : n≠0) (l : PrimeDiv n) :
    primeCount p n l = finrank (ZMod n ⧸ primeIdeal n l) (PrefixReduction (primeIdeal n l) (p+1)) := by
  letI : (primeIdeal n l).IsMaximal := primeIdeal_maximal l
  rw [quotient_residue_rank p (Int.castRingHom (ZMod n)) (int_surj n) (primeIdeal n l)]
  unfold primeCount
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  change _ ↔ (∀ x : ZMod n,x*(symmetry p i : ZMod n)=0→x∈primeIdeal n l)
  rw [ann_at_prime_iff hn l,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd,
    (prime_of_pd l).pow_dvd_iff_le_factorization (by
      have h := symmetry_ne_zero p i
      simpa using h),not_le]

theorem width_eq_valuationWidth {n : ℕ} (hn : n≠0) :
    width (primeIdeal n) (p+1)=valuationWidth p n := by
  unfold width valuationWidth
  apply Finset.sup_congr rfl
  intro l _
  exact (primeCount_eq_rank p hn l).symm

/-- A universal tableau with the exact integral-quotient valuation
width exists over every nonzero finite residue ring. -/
theorem valuation_exact_erk {n : ℕ} (hn : n≠0) :
    ∃ A : Matrix (Fin (valuationWidth p n)) (Fin (valuationWidth p n)) (ZMod n),
      (∀ i j,i≤j→A i j=0) ∧ (outputMap A (p+1)).range=feasible (ZMod n) (p+1) := by
  have hf : Module.Finite (ZMod n) (feasible (ZMod n) (p+1)) :=
    Module.Finite.of_surjective (quotientRows p (Int.castRingHom (ZMod n)) (int_surj n))
      (quotientRows_surjective p _ _)
  rw [←width_eq_valuationWidth p hn]
  exact SemilocalUniversalWidth.exists_optimal_erk (primeIdeal n) primeIdeal_maximal
    (primeIdeal_injective n) (fun J _=>primeIdeal_all hn J) p hf

theorem valuation_lower {n : ℕ} (hn : n≠0) {s : ℕ}
    (A : Matrix (Fin s) (Fin s) (ZMod n))
    (hU : (outputMap A (p+1)).range=feasible (ZMod n) (p+1)) :
    valuationWidth p n≤s := by
  rw [←width_eq_valuationWidth p hn]
  exact universal_lower (primeIdeal n) primeIdeal_maximal A hU

theorem valuation_exact_sdirk {n : ℕ} (hn : n≠0) [Nontrivial (ZMod n)] (a : ZMod n) :
    ∃ A : Matrix (Fin (valuationWidth p n)) (Fin (valuationWidth p n)) (ZMod n),
      (∀ i j,i<j→A i j=0) ∧ (∀ i,A i i=a) ∧
      (outputMap A (p+1)).range=feasible (ZMod n) (p+1) := by
  have hf : Module.Finite (ZMod n) (feasible (ZMod n) (p+1)) :=
    Module.Finite.of_surjective (quotientRows p (Int.castRingHom (ZMod n)) (int_surj n))
      (quotientRows_surjective p _ _)
  rw [←width_eq_valuationWidth p hn]
  exact SemilocalUniversalWidth.exists_optimal_sdirk (primeIdeal n) primeIdeal_maximal
    (primeIdeal_injective n) (fun J _=>primeIdeal_all hn J) p hf a


end
end RKResearch.Certified.IntegerNewtonZModWidth
