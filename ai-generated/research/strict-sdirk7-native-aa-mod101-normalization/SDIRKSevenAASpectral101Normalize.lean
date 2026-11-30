module
public import SDIRKSevenAASpectral101Sample
public import SDIRKSevenAAQuotDegree
public import SDIRKSevenAASpectral101WideSound
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.CoefficientResultant

noncomputable section
set_option maxRecDepth 8192
set_option linter.style.haveILetI false

/-- A verified inverse in the *whole* quotient certifies ordinary
polynomial coprimality, regardless of irreducibility of the modulus. -/
theorem coprime_of_residue_unit {R : Type*} [CommRing R] (p q : R[X])
    (h : IsUnit (MonicQuotient.mk p q)) : IsCoprime p q := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective u
  change MonicQuotient.mk p q*MonicQuotient.mk p v=1 at hu
  rw [←map_mul,←map_one (MonicQuotient.mk p)] at hu
  obtain ⟨k,hk⟩ := (MonicQuotient.mk_eq_mk _ _ _).mp hu
  refine ⟨-k,v,?_⟩
  have eq : q*v=1+p*k := (sub_eq_iff_eq_add.mp hk).trans (add_comm _ _)
  rw [mul_comm v q, eq]
  ring

theorem bar101_strip_cancel (d : aaJointStrip∣aaJointResultant) :
    bar101 aaJointResultant=bar101 aaJointStrip*bar101 aaJointQuotient := by
  have e := modByMonic_add_div aaJointResultant aaJointStrip
  rw [(modByMonic_eq_zero_iff_dvd aaJointStrip_monic).mpr d,zero_add] at e
  change aaJointResultant.map ZTo101=aaJointStrip.map ZTo101*aaJointQuotient.map ZTo101
  rw [←e,Polynomial.map_mul]
  rfl

theorem res101_factor_from_reads (strip : aaJointStrip∣aaJointResultant)
    (prev : List Spectral101Entry) (a : Spectral101Entry)
    (hf : res101ReadVal a (res101F a)=0) (hh : res101ReadVal a (res101H a)=0)
    (units : res101UnitChecks prev a=true) :
    res101Modulus a∣bar101 aaJointQuotient ∧ IsCoprime (res101Product prev) (res101Modulus a) := by
  let ev := (MonicQuotient.mk (res101Modulus a)).comp (Polynomial.mapRingHom ZTo101)
  let x := res101ReadVal a (res101Z a)
  rw [res101F_read] at hf
  rw [res101H_read] at hh
  have e := fixedResultant_eq_zero_of_common_root (fun i=>ev (primaryInZ i))
    (fun i=>ev (secondaryInZ i)) (by decide : 0<30+92) x hf hh
  rw [fixedResultant_map] at e
  change MonicQuotient.mk (res101Modulus a) (bar101 aaJointResultant)=0 at e
  rw [bar101_strip_cancel strip,map_mul] at e
  have unit := res101Mask_read prev a units
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp unit
  have z : MonicQuotient.mk (res101Modulus a) (bar101 aaJointQuotient)=0 := by
    let g := MonicQuotient.mk (res101Modulus a) (bar101 aaJointStrip)
    let r := MonicQuotient.mk (res101Modulus a) (bar101 aaJointQuotient)
    change g*v=1 at hv
    change g*r=0 at e
    change r=0
    calc
      r = r*(g*v) := by rw [hv,mul_one]
      _ = (g*r)*v := by ring
      _ = 0 := by rw [e,zero_mul]
  have zd := (MonicQuotient.mk_eq_mk (res101Modulus a) (bar101 aaJointQuotient) 0).mp
    (z.trans (map_zero (MonicQuotient.mk (res101Modulus a))).symm)
  refine ⟨by simpa only [sub_zero] using zd,?_⟩
  exact (coprime_of_residue_unit _ _ (res101Prefix_read prev a units)).symm

theorem res101_factor_sound (strip : aaJointStrip∣aaJointResultant)
    (prev : List Spectral101Entry) (a : Spectral101Entry)
    (receipt : res101OnePass prev a=true) :
    res101Modulus a∣bar101 aaJointQuotient ∧ IsCoprime (res101Product prev) (res101Modulus a) := by
  simp only [res101OnePass,Bool.and_eq_true] at receipt
  exact res101_factor_from_reads strip prev a (res101Zeros_sound a _ receipt.1.1)
    (res101Zeros_sound a _ receipt.1.2) receipt.2

theorem res101Product_append (a b : List Spectral101Entry) :
    res101Product (a++b)=res101Product a*res101Product b := by simp [res101Product]

theorem res101Product_singleton (a : Spectral101Entry) : res101Product [a]=res101Modulus a := by
  simp [res101Product]

theorem res101Run_sound (strip : aaJointStrip∣aaJointResultant) (prev tail : List Spectral101Entry)
    (base : res101Product prev∣bar101 aaJointQuotient)
    (p : res101Run prev tail=true) : res101Product (prev++tail)∣bar101 aaJointQuotient := by
  induction tail generalizing prev with
  | nil => simpa only [List.append_nil] using base
  | cons a tail ih =>
    simp only [res101Run,Bool.and_eq_true] at p
    obtain ⟨d,c⟩ := res101_factor_sound strip prev a p.1
    have e : res101Product (prev++[a])∣bar101 aaJointQuotient := by
      rw [res101Product_append,res101Product_singleton]
      exact c.mul_dvd base d
    simpa only [List.append_assoc,List.singleton_append] using ih (prev++[a]) e p.2

theorem res101Product_monic (a : List Spectral101Entry) : (res101Product a).Monic := by
  induction a with
  | nil => exact monic_one
  | cons c a ih => exact (res101Modulus_monic c).mul ih

theorem res101Product_degree (a : List Spectral101Entry) :
    (res101Product a).natDegree=(a.map Spectral101Entry.width).sum := by
  haveI : Fact (1<(101:Nat)) := ⟨by decide⟩
  induction a with
  | nil => simp [res101Product]
  | cons c a ih =>
    change (res101Modulus c*res101Product a).natDegree=c.width+(a.map Spectral101Entry.width).sum
    rw [(res101Modulus_monic c).natDegree_mul (res101Product_monic a),res101Modulus_degree,ih]

def spectral101Polynomial : Mod101[X] := res101Product spectral101Entries

theorem spectral101Polynomial_monic : spectral101Polynomial.Monic := res101Product_monic _

theorem spectral101Polynomial_degree : spectral101Polynomial.natDegree=1757 := by
  rw [spectral101Polynomial,res101Product_degree]
  decide

theorem group101_join : (res101Group0++res101Group1)++res101Group2=spectral101Entries := by
  rfl

theorem res101_whole_divides (strip : aaJointStrip∣aaJointResultant)
    (r0 : res101Passed0=true) (r1 : res101Passed1=true) (r2 : res101WidePassed=true) :
    spectral101Polynomial∣bar101 aaJointQuotient := by
  have e0 := res101Run_sound strip [] res101Group0
    (one_dvd (bar101 aaJointQuotient)) r0
  rw [List.nil_append] at e0
  have e1 := res101Run_sound strip res101Group0 res101Group1 e0 r1
  obtain ⟨⟨F,H⟩,units⟩ := res101Wide_sound r2
  obtain ⟨dv,cp⟩ := res101_factor_from_reads strip (res101Group0++res101Group1) res101LargeEntry F H units
  have ee : res101Group2=[res101LargeEntry] := rfl
  unfold spectral101Polynomial
  rw [←group101_join,ee,res101Product_append,res101Product_singleton]
  exact cp.mul_dvd e1 dv

/-- Exact normalized coefficient identification modulo 101. The
nonzero scale is immaterial for the monic spectral quotient; no
huge Sylvester determinant or rational-root enumeration is trusted. -/
theorem aa_stripped_mod101_normalized_of_replays (strip : aaJointStrip∣aaJointResultant)
    (r0 : res101Passed0=true) (r1 : res101Passed1=true) (r2 : res101WidePassed=true)
    (q : spectral101SamplePassed=true) :
    ∃ c : Mod101,c≠0 ∧ bar101 aaJointQuotient=C c*spectral101Polynomial := by
  haveI : Fact (1<(101:Nat)) := ⟨by decide⟩
  have neR := aaJointResultant_mod101_nonzero_of_sample q
  have ne : bar101 aaJointQuotient≠0 := by
    intro zero
    exact neR (by rw [bar101_strip_cancel strip,zero,mul_zero])
  obtain ⟨v,hv⟩ := res101_whole_divides strip r0 r1 r2
  have vn : v≠0 := fun z=>ne (by rw [hv,z,mul_zero])
  have deg := spectral101Polynomial_monic.natDegree_mul' vn
  rw [←hv,spectral101Polynomial_degree] at deg
  have bd := (natDegree_map_le (p:=aaJointQuotient) (f:=ZTo101)).trans aaJointQuotient_degree_le
  change (bar101 aaJointQuotient).natDegree≤1757 at bd
  have vd : v.natDegree=0 := by omega
  have e : v=C (v.coeff 0) := eq_C_of_natDegree_eq_zero vd
  refine ⟨v.coeff 0,?_ ,?_⟩
  · intro z
    exact vn (by rw [e,z,C_0])
  · calc
      _ = spectral101Polynomial*v := hv
      _ = spectral101Polynomial*C (v.coeff 0) := congrArg (spectral101Polynomial*·) e
      _ = _ := mul_comm _ _

theorem aa_stripped_mod101_degree_of_replays (strip : aaJointStrip∣aaJointResultant)
    (r0 : res101Passed0=true) (r1 : res101Passed1=true) (r2 : res101WidePassed=true)
    (q : spectral101SamplePassed=true) : (bar101 aaJointQuotient).natDegree=1757 := by
  haveI : Fact (1<(101:Nat)) := ⟨by decide⟩
  obtain ⟨c,n,h⟩ := aa_stripped_mod101_normalized_of_replays strip r0 r1 r2 q
  rw [h,mul_comm,spectral101Polynomial_monic.natDegree_mul' (C_ne_zero.mpr n),natDegree_C,add_zero,
    spectral101Polynomial_degree]

#print axioms res101_factor_sound
#print axioms aa_stripped_mod101_normalized_of_replays
#print axioms aa_stripped_mod101_degree_of_replays

end
end RKResearch.Certified.MixedResidue.AAFour
end
