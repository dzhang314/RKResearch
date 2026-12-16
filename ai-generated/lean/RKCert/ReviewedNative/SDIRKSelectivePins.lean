module

public import RKCert.ReviewedNative.AffineClockQuadrature
public import RKCert.ReviewedNative.SDIRKExactSeedLifts
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The arbitrary paid-field two-order lift with only pins nonzero -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open AffineClockQuadrature NewtonTail ParametricNodalMoments
open scoped Matrix

/-- Append exactly p+1 physical stages to any diagonal-one method
of order at least p−2. The p+1 canonical reflected clocks are
already distinct over the paid field; this very grid is a big
enough finite box for choosing the single affine weight parameter.
Only the trailing pin weights must be nonzero. -/
theorem exists_paidSelectiveReflectedLift {K : Type*} [Field K] {old p : ℕ}
    {A : Matrix (Fin old) (Fin old) K} {b : Fin old → K}
    (three : 3≤p) (hold : HasOrder (p-2) A b) (paid : (p.factorial : K) ≠ 0)
    (lower : A.IsLowerTriangular) (diag : ∀ i, A i i=1) :
    ∃ (A' : Matrix (Fin (old+(p+1))) (Fin (old+(p+1))) K)
      (b' : Fin (old+(p+1)) → K),
      A'.IsLowerTriangular ∧ (∀ i, A' i i=1) ∧ HasOrder p A' b' ∧ ¬HasOrder (p+1) A' b' := by
  classical
  let q := (p-1)/2-1
  let a := p/2
  let f := p+1-a
  have size : f+a=p+1 := by dsimp [f,a]; omega
  have fits : 2*q+1≤p-2 := by dsimp [q]; omega
  have oldPaid : ((2*q+1).factorial : K) ≠ 0 := by
    obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial (show 2*q+1≤p by omega)
    intro no
    exact paid (by rw [hk,Nat.cast_mul,no,zero_mul])
  obtain ⟨D,decode⟩ := exists_paidHilbertDecoder (fun t ht => hold t (ht.trans fits)) oldPaid
  have den (k : ℕ) (pos : 0<k) (small : k≤p) : (k : K) ≠ 0 :=
    natCast_ne_zero_of_paid_factorial paid pos small
  let grid : Fin (a+f) → K := reflectedSite 1
  have gridInjective : Function.Injective grid :=
    reflectedSite_injective_of_paid_casts_up_to 1 one_ne_zero (by omega) (by omega) den
  let x : Fin f → K := fun i => grid (i.natAdd a)
  let c : Fin f ⊕ Fin a → K := Sum.elim x (reflectedSite 1)
  let e : Fin f ⊕ Fin a ≃ Fin (a+f) := (Equiv.sumComm _ _).trans finSumFinEquiv
  have placed : c = grid ∘ e := by
    funext i
    cases i <;> rfl
  have distinct : Function.Injective c := by
    rw [placed]
    exact gridInjective.comp e.injective
  let box : Finset K := Finset.univ.image grid
  have cardBox : box.card=p+1 := by
    calc
      box.card = a+f := by simp [box,Finset.card_image_of_injective _ gridInjective]
      _ = p+1 := by omega
  let pins : Finset (Fin f ⊕ Fin a) := Finset.univ.image Sum.inr
  have cardPins : pins.card=a := by
    simp [pins,Finset.card_image_of_injective _ Sum.inr_injective]
  have count : Fintype.card (Fin f ⊕ Fin a)=p+1 := by simp [size]
  have wide : pins.card+1<box.card := by rw [cardPins,cardBox]; dsimp [a]; omega
  obtain ⟨w,nonzero,quad₀,bad₀⟩ :=
    exists_inverseIndex_affine_quadrature_selected_on_box c distinct count pins box wide
  have reads (j : ℕ) : TwoOrderMomentTail.read w c j 1 = ∑ i, w i * c i^j := by
    simp only [TwoOrderMomentTail.read_eq_moment_of_field,one_mul,dotProduct,Pi.pow_apply]
  have quad (j : ℕ) (hj : j<p) : TwoOrderMomentTail.read w c j 1 = 1/((j+1 : ℕ) : K) :=
    (reads j).trans (quad₀ j hj)
  have bad : TwoOrderMomentTail.read w c p 1 ≠ 1/((p+1 : ℕ) : K) := by rwa [reads]
  have pinLive (i : Fin a) : w (Sum.inr i) ≠ 0 :=
    nonzero _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have width : q+a<p := by dsimp [q,a]; omega
  have split : p≤2*(q+1)+2 := by dsimp [q]; omega
  have range : p≤(q+1)+a+1 := by dsimp [q,a]; omega
  have out := exists_paidExactReflectedOfDecodedWeights hold width split range den D decode
    1 one_ne_zero lower diag x w pinLive quad bad
  rw [size] at out
  exact out

/-- Append any number of the same-parity two-order extensions to a
genuine exact-order seed. The width is the sum of the p+1 physical
rows at each successive lift; no copying or bank assumption enters
this extension beyond the supplied seed. -/
theorem exists_paidSelectiveReflectedExtension {K : Type*} [Field K] {old r : ℕ}
    {A : Matrix (Fin old) (Fin old) K} {b : Fin old → K}
    (positive : 0<r) (hold : HasOrder r A b) (exactOrder : ¬HasOrder (r+1) A b)
    (lower : A.IsLowerTriangular) (diag : ∀ i, A i i=1)
    (k : ℕ) (paid : ((r+2*k).factorial : K) ≠ 0) :
    ∃ (A' : Matrix (Fin (old+k*(r+k+2))) (Fin (old+k*(r+k+2))) K)
      (b' : Fin (old+k*(r+k+2)) → K),
      A'.IsLowerTriangular ∧ (∀ i, A' i i=1) ∧ HasOrder (r+2*k) A' b' ∧
        ¬HasOrder (r+2*k+1) A' b' := by
  induction k with
  | zero =>
    rw [show old+0*(r+0+2)=old by omega, show r+2*0=r by omega]
    exact ⟨A,b,lower,diag,hold,exactOrder⟩
  | succ k ih =>
    let t := r+2*(k+1)
    have earlier : ((r+2*k).factorial : K) ≠ 0 := by
      obtain ⟨j,hj⟩ := Nat.factorial_dvd_factorial (show r+2*k≤r+2*(k+1) by omega)
      intro no
      exact paid (by rw [hj,Nat.cast_mul,no,zero_mul])
    obtain ⟨B,c,lo,di,ord,_⟩ := ih earlier
    have enough : HasOrder (t-2) B c := by
      rw [show t-2=r+2*k by dsimp [t]; omega]
      exact ord
    have next := exists_paidSelectiveReflectedLift (show 3≤t by dsimp [t]; omega) enough paid lo di
    have count : (old+k*(r+k+2))+(t+1) = old+(k+1)*(r+(k+1)+2) := by
      dsimp [t]
      ring
    rw [count] at next
    exact next

end RKResearch.Certified.SDIRKReusableCohorts
