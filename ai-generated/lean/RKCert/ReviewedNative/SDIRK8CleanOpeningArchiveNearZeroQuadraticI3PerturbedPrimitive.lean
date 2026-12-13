module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3ShortCut
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Reuse the literal W=0 cofactor fits for an order-19 change
of ordinate. Evaluate the same section polynomials in the
original domain before taking any diagonal cutoff. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open ArchiveQ0 (cut rearGuard)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open RKResearch.Certified.PolynomialFourColumnGuard

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem quadratic_I3_divX_congr {P Q : K[X]} (n : ℕ)
    (h : (X:K[X])^(n+1)∣P-Q) : (X:K[X])^n∣P.divX-Q.divX := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have e:=X_pow_dvd_iff.mp h (i+1) (Nat.add_lt_add_right hi 1)
  simpa only [coeff_sub,coeff_divX] using e

theorem actual_quadratic_perturbed_guard_head (a b : K) (ha : a^2=2) (hb : b^2=3) (v : K[X])
    (hv : v.coeff 0=(3+b)/2) :
    let s:=1+a
    let c:=(3+b)/2
    (rearGuard (C s)*rearGuard v).coeff 0=rearGuard s*rearGuard c ∧
      rearGuard s*rearGuard c≠0 := by
  let s:=1+a
  let c:=(3+b)/2
  have us : s^2-2*s-1=0 := by dsimp only [s]; linear_combination ha
  have vc : 2*c^2-6*c+3=0 := by dsimp only [c]; linear_combination (1/2:K)*hb
  have s0 : s≠0 := by intro e; rw [e] at us; norm_num at us
  have s1 : s≠1 := by intro e; rw [e] at us; norm_num at us
  have s2 : s≠2 := by intro e; rw [e] at us; norm_num at us
  have c0 : c≠0 := by intro e; rw [e] at vc; norm_num at vc
  have c1 : c≠1 := by intro e; rw [e] at vc; norm_num at vc
  have c2 : c≠2 := by intro e; rw [e] at vc; norm_num at vc
  have guard (x : K) (h0 : x≠0) (h1 : x≠1) (h2 : x≠2) : rearGuard x≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h0) (pow_ne_zero 2 (sub_ne_zero.mpr h1)))
      (sub_ne_zero.mpr h2)
  let f : K[X]→+*K:=constantCoeff
  have fs : f (C s)=s := coeff_C_zero
  have fv : f v=c := hv
  refine ⟨?_,mul_ne_zero (guard s s0 s1 s2) (guard c c0 c1 c2)⟩
  change f (rearGuard (C s)*rearGuard v)=rearGuard s*rearGuard c
  simp only [rearGuard,map_mul,map_pow,map_sub,map_one,map_ofNat,fs,fv]

omit [CharZero K] in
private theorem i3_perturbed_section_congr (u v w : K[X]) (n : ℕ)
    (guardV : rearGuard u*rearGuard v≠0) (guardW : rearGuard u*rearGuard w≠0)
    (near : (X:K[X])^n∣w-v) (i : Fin 4) :
    (X:K[X])^n∣archiveSectionCofactors X u w i-archiveSectionCofactors X u v i := by
  let P:=archiveSectionCofactors (C (X:K[X])) (C u) (X:(K[X])[X]) i
  have ev (x : K[X]) (hg : rearGuard u*rearGuard x≠0) : P.eval x=archiveSectionCofactors X u x i := by
    have live : archiveSectionGuard (X:K[X]) u x≠0 := by
      simpa only [archiveSectionGuard,mul_assoc] using mul_ne_zero (pow_ne_zero 4 (X_ne_zero (R:=K))) hg
    let f:=evalRingHom x
    have l : archiveSectionGuard (f (C (X:K[X]))) (f (C u)) (f (X:(K[X])[X]))≠0 := by
      simpa only [f,coe_evalRingHom,eval_C,eval_X] using live
    simpa only [P,f,coe_evalRingHom,eval_C,eval_X] using
      archive_section_cofactors_map f (C (X:K[X])) (C u) (X:(K[X])[X]) l i
  rw [←ev v guardV,←ev w guardW]
  exact dvd_trans near (sub_dvd_eval_sub w v P)

theorem actual_quadratic_perturbed_primitive_packet (a b : K) (ha : a^2=2) (hb : b^2=3)
    (v₁ : K[X]) (near : (X:K[X])^19∣v₁-quadraticJetCentre b (quadraticLiteralJet a b)) :
    let u:=C (1+a)
    let v₀:=quadraticJetCentre b (quadraticLiteralJet a b)
    let p₀:=archiveSectionCofactors (X:K[X]) u v₀
    let p₁:=archiveSectionCofactors (X:K[X]) u v₁
    rearGuard u*rearGuard v₀≠0 ∧ rearGuard u*rearGuard v₁≠0 ∧
      (∀ i : Fin 3,p₀ i.castSucc=X*(p₀ i.castSucc).divX ∧
        p₁ i.castSucc=X*(p₁ i.castSucc).divX) ∧
      (p₀ 1).divX.coeff 0=0 ∧ (p₀ 2).divX.coeff 0=0 ∧
      (p₁ 1).divX.coeff 0=0 ∧ (p₁ 2).divX.coeff 0=0 ∧
      (∀ i : Fin 4,(X:K[X])^18∣(p₁ i).divX-(p₀ i).divX) := by
  let u:=C (1+a)
  let v₀:=quadraticJetCentre b (quadraticLiteralJet a b)
  let p₀:=archiveSectionCofactors (X:K[X]) u v₀
  let p₁:=archiveSectionCofactors (X:K[X]) u v₁
  let q:=quadraticW0StrippedPolynomial a b ha hb
  have v0 : v₀.coeff 0=(3+b)/2 := by simp [v₀,quadraticJetCentre]
  have v1 : v₁.coeff 0=(3+b)/2 := by
    have e:=X_pow_dvd_iff.mp near 0 (by decide)
    rw [coeff_sub] at e
    exact (sub_eq_zero.mp e).trans v0
  have g (v : K[X]) (hv : v.coeff 0=(3+b)/2) : rearGuard u*rearGuard v≠0 := by
    obtain ⟨read,nonzero⟩:=actual_quadratic_perturbed_guard_head a b ha hb v hv
    intro bad
    change (rearGuard u*rearGuard v).coeff 0=_ at read
    exact nonzero (by rw [←read,bad,coeff_zero])
  have g0:=g v₀ v0
  have g1:=g v₁ v1
  have δ (i : Fin 4) : (X:K[X])^19∣p₁ i-p₀ i :=
    i3_perturbed_section_congr u v₀ v₁ 19 g0 g1 near i
  have h0 (i : Fin 3) : (X:K[X])^31∣p₀ i.castSucc-X*q i.castSucc := by
    have fg:=actual_quadratic_W0_three_residuals a b ha hb i
    have fn : (X:K[X])^(2+31)∣
        undo (cut X u) (cut X v₀)
          (residualCofactors X (rearGuard u) (rearGuard v₀) (cofactors (normalized (X:K[X]) u v₀)))
          i.castSucc-(X:K[X])^2*(X*q i.castSucc) := by
      rw [←mul_assoc,←pow_succ]
      exact fg
    exact actual_quadratic_cofactor_of_normalized_packet u v₀ _ g0 i 31 fn
  have a0 (i : Fin 3) : (X:K[X])^2∣p₀ i.castSucc-X*q i.castSucc :=
    dvd_trans (pow_dvd_pow X (by decide)) (h0 i)
  have a1 (i : Fin 3) : (X:K[X])^2∣p₁ i.castSucc-X*q i.castSucc := by
    rw [show p₁ i.castSucc-X*q i.castSucc=
      (p₁ i.castSucc-p₀ i.castSucc)+(p₀ i.castSucc-X*q i.castSucc) by ring]
    exact dvd_add (dvd_trans (pow_dvd_pow X (by decide)) (δ i.castSucc)) (a0 i)
  have factor (p r : K[X]) (h : (X:K[X])^2∣p-X*r) : p=X*p.divX := by
    have e:=X_pow_dvd_iff.mp h 0 (by decide)
    rw [coeff_sub,coeff_X_mul_zero,sub_zero] at e
    have x:=X_mul_divX_add p
    rw [e,map_zero,add_zero] at x
    exact x.symm
  have zero (p r : K[X]) (h : (X:K[X])^2∣p-X*r) (zr : r.coeff 0=0) :
      p.divX.coeff 0=0 := by
    have e:=X_pow_dvd_iff.mp h 1 (by decide)
    rw [coeff_sub,coeff_X_mul,zr,sub_zero] at e
    rw [coeff_divX]
    exact e
  have z :(q 1).coeff 0=0 ∧ (q 2).coeff 0=0 := actual_quadratic_W0_short_input_zeros a b ha hb
  change rearGuard u*rearGuard v₀≠0 ∧ rearGuard u*rearGuard v₁≠0 ∧
    (∀ i : Fin 3,p₀ i.castSucc=X*(p₀ i.castSucc).divX ∧ p₁ i.castSucc=X*(p₁ i.castSucc).divX) ∧
    (p₀ 1).divX.coeff 0=0 ∧ (p₀ 2).divX.coeff 0=0 ∧
    (p₁ 1).divX.coeff 0=0 ∧ (p₁ 2).divX.coeff 0=0 ∧
    (∀ i : Fin 4,(X:K[X])^18∣(p₁ i).divX-(p₀ i).divX)
  exact ⟨g0,g1,fun i=>⟨factor _ _ (a0 i),factor _ _ (a1 i)⟩,
    zero _ _ (a0 1) z.1,zero _ _ (a0 2) z.2,zero _ _ (a1 1) z.1,zero _ _ (a1 2) z.2,
    fun i=>quadratic_I3_divX_congr 18 (δ i)⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
