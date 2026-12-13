module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRightMassDefect
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact common suffix, and why its four product bands
need 16, 15, 15 and 14 slots. All precision losses are earned
by visible X multipliers in the polynomial ring. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (readTerminal)

def quadraticI3SuffixBands {R : Type*} [CommRing R] (Lx Lz P F : R) : Fin 4→R :=
  ![Lz*P,Lx*P,Lz*F,Lx*F]

def quadraticI3SuffixFromBands {R : Type*} [CommRing R] (g : R) (B : Fin 4→R) : Fin 3→R :=
  ![B 0,(1-4*g)*B 0+g*(B 1+B 2),g*(1-4*g)*B 1+g^2*B 3]

def quadraticI3SuffixHead {R : Type*} [CommRing R] (S : Fin 3→R) (T : ℕ→R) (j : ℕ) : R :=
  ((j+1:ℕ):R)*((j+2:ℕ):R)*S 0*T (j+2)-((j+1:ℕ):R)*S 1*T (j+1)+S 2*T j

theorem quadratic_I3_mass_defect_suffix_read {R : Type*} [CommRing R]
    (g Lx Lz P F : R) (T : ℕ→R) (j : ℕ) :
    readTerminal g [some ⟨g*Lx,Lz⟩,some ⟨(1-4*g)*P+g*F,P⟩] T j=
      quadraticI3SuffixHead (quadraticI3SuffixFromBands g (quadraticI3SuffixBands Lx Lz P F)) T j := by
  simp [readTerminal,quadraticI3SuffixHead,quadraticI3SuffixFromBands,quadraticI3SuffixBands] <;> ring

section Precision
variable {K : Type*} [CommRing K]

private theorem i3_band_narrow {x y : K[X]} {a b : ℕ} (h : a≤b) (fit : (X:K[X])^b∣x-y) :
    (X:K[X])^a∣x-y :=
  dvd_trans (pow_dvd_pow (X:K[X]) h) fit

private theorem i3_band_product {x y z w : K[X]} {n : ℕ}
    (h : (X:K[X])^n∣x-y) (e : (X:K[X])^n∣z-w) : (X:K[X])^n∣x*z-y*w := by
  rw [show x*z-y*w=(x-y)*z+y*(z-w) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h z) (dvd_mul_of_dvd_right e y)

private theorem i3_band_shift (k n : ℕ) {p : K[X]} (h : (X:K[X])^n∣p) :
    (X:K[X])^(k+n)∣(X:K[X])^k*p := by
  rw [pow_add]
  exact mul_dvd_mul_left _ h

theorem quadratic_I3_suffix_operand_budgets (Lx Lz P F lx lz p f : K[X])
    (hLz : (X:K[X])^16∣Lz-lz) (hLx : (X:K[X])^15∣Lx-lx)
    (hP : (X:K[X])^16∣P-p) (hF : (X:K[X])^15∣F-f) :
    (X:K[X])^16∣Lz*P-lz*p ∧ (X:K[X])^15∣Lx*P-lx*p ∧
      (X:K[X])^15∣Lz*F-lz*f ∧ (X:K[X])^14∣Lx*F-lx*f := by
  exact ⟨i3_band_product hLz hP,i3_band_product hLx (i3_band_narrow (by decide) hP),
    i3_band_product (i3_band_narrow (by decide) hLz) hF,
    i3_band_product (i3_band_narrow (by decide) hLx) (i3_band_narrow (by decide) hF)⟩

theorem quadratic_I3_suffix_band_budgets (A B : Fin 4→K[X])
    (h0 : (X:K[X])^16∣A 0-B 0) (h1 : (X:K[X])^15∣A 1-B 1)
    (h2 : (X:K[X])^15∣A 2-B 2) (h3 : (X:K[X])^14∣A 3-B 3) (j : Fin 3) :
    (X:K[X])^16∣quadraticI3SuffixFromBands X A j-quadraticI3SuffixFromBands X B j := by
  let g : K[X]:=X
  fin_cases j
  · exact h0
  · change g^16∣(1-4*g)*A 0+g*(A 1+A 2)-((1-4*g)*B 0+g*(B 1+B 2))
    rw [show (1-4*g)*A 0+g*(A 1+A 2)-((1-4*g)*B 0+g*(B 1+B 2))=
      (1-4*g)*(A 0-B 0)+g*((A 1-B 1)+(A 2-B 2)) by ring]
    have h : g^16∣g*((A 1-B 1)+(A 2-B 2)) := by
      simpa only [pow_one,g] using i3_band_shift 1 15 (dvd_add h1 h2)
    exact dvd_add (dvd_mul_of_dvd_right h0 (1-4*g)) h
  · change g^16∣g*(1-4*g)*A 1+g^2*A 3-(g*(1-4*g)*B 1+g^2*B 3)
    rw [show g*(1-4*g)*A 1+g^2*A 3-(g*(1-4*g)*B 1+g^2*B 3)=
      (1-4*g)*(g*(A 1-B 1))+g^2*(A 3-B 3) by ring]
    have h : g^16∣g*(A 1-B 1) := by
      simpa only [pow_one,g] using i3_band_shift 1 15 h1
    exact dvd_add (dvd_mul_of_dvd_right h (1-4*g)) (i3_band_shift 2 14 h3)

end Precision

theorem actual_quadratic_W0_I3_left_x_core_15 {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (T : K[X])
    (fit : let u:=C (1+a)
      let v:=quadraticJetCentre b (quadraticLiteralJet a b)
      let q:=quadraticW0StrippedPolynomial a b ha hb
      (X:K[X])^16∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
        (quadraticI3ShortDeck u v q 3).x-X*T) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (X:K[X])^15∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
      quadraticI3LeftCore X u v (q 0) (q 2).divX-T := by
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let A:=quadraticI3LeftCore X u v (q 0) (q 2).divX
  have hn : (q 2).coeff 0=0 := (actual_quadratic_W0_short_input_zeros a b ha hb).2
  change (X:K[X])^16∣S*(quadraticI3ShortDeck u v q 3).x-X*T at fit
  rw [quadratic_I3_short_deck_left_x u v q hn] at fit
  change (X:K[X])^16∣S*(X*A)-X*T at fit
  rw [show S*(X*A)-X*T=X*(S*A-T) by ring,show (X:K[X])^16=X*X^15 from pow_succ' (X:K[X]) 15] at fit
  exact (mul_dvd_mul_iff_left X_ne_zero).mp fit

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
