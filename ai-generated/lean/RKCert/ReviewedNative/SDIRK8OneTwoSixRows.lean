module

public import RKCert.ReviewedNative.SDIRK8SourceQuarticCoordinates
public import RKCert.ReviewedNative.SDIRK8SignedFiveLocalBank

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open CubicReads FrontRead RearRead ClockPolynomialMoments ShiftedWords
open GradedPathHeight GradedPathHeight.Profile
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

theorem first_two_factor_col (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {z u v k l : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (one : (forwardProfile short).PairAt 1 u v) (dOne : nodes A u≠nodes A v)
    (two : (forwardProfile short).PairAt 2 k l) (dTwo : nodes A k≠nodes A l)
    (tail : Fin 5→Fin (s+1)) (sing : ∀ j,(forwardProfile short).Alone (7-j.val) (tail j)) :
    let X:=nodes A
    let U:=earlyQuartic g (X k+X l) (X k*X l)
    b z=0 ∧ signedSecond A b z=0 ∧
    ∀ r : Fin (s+1)→K,r z=0→(forwardProfile short).Col 3 (fun i=>r i*U (X i)) := by
  let D:=forwardProfile short
  let X:=nodes A
  let U:=earlyQuartic g (X k+X l) (X k*X l)
  obtain ⟨_,pure,bz,_⟩:=first_two_source_only o w low nz hd short src one dOne two dTwo tail sing
  obtain ⟨_,_,_,_,pu,pv⟩:=first_two_donor_quadratic o w low nz hd short src one dOne two dTwo tail sing
  have zD : signedSecond A b z=0:=by
    have ann : signedSecond A b∈silentRows A 5:=by rw [←second_combo];exact (term_membership o).2.1
    have eq:=mem_silent.mp ann _ (treeSpace_mono A (by decide : 2≤5) (zeroSpace_le_treeSpace A 2 pure))
    simpa only [row_apply,dotProduct_single_one] using eq
  refine ⟨bz,zD,?_⟩
  intro r rz i hi nonzero
  by_contra! small
  change D.level i<3 at small
  have pos : D.level i=0 ∨ D.level i=1 ∨ D.level i=2:=by omega
  apply nonzero
  change r i*U (X i)=0
  rcases pos with h|h|h
  · rw [src.2.2 i hi h,rz,zero_mul]
  · have roots {j : Fin (s+1)} (q : shift A g j^2-2*g*shift A g j-g^2=0) :
        U (X j)=0:=by
      change (X j^2-4*g*X j+2*g^2)*_=0
      apply mul_eq_zero_of_left
      change (X j-g*1)^2-2*g*(X j-g*1)-g^2=0 at q
      linear_combination q
    rcases one.cover i hi h with hu|hv
    · rw [hu,roots pu,mul_zero]
    · rw [hv,roots pv,mul_zero]
  · rcases two.cover i hi h with hk|hl
    · rw [hk]
      unfold U earlyQuartic
      ring
    · rw [hl]
      unfold U earlyQuartic
      ring

variable {D : Profile (edgeMatrix A g) b 7}

omit [CharZero K] in
theorem cut_polynomial_sum (h : ∀ i,D.active i) (tail : Fin 5→Fin (s+1))
    (sing : ∀ j,D.Alone (7-j.val) (tail j)) (r : Fin (s+1)→K) (p : List K) (j : ℕ)
    (col : D.Col 3 (fun i=>r i*horner (nodes A i) p)) :
    (∑ k,(r (tail k)*horner (nodes A (tail k)) p)*nodes A (tail k)^j)=
      ∑ i,r i*nodes A i^j*horner (nodes A i) p := by
  have q:=D.five_suffix_sum tail sing h col (fun i=>nodes A i^j)
  change (∑ i,nodes A i^j*(r i*horner (nodes A i) p))=∑ k,nodes A (tail k)^j*(_*_) at q
  simpa only [mul_left_comm,mul_assoc,mul_comm] using q.symm

/-- Four ordinary and two signed moments of the same five physical masses.
A collision with an unmarked receiver multiplies its actual mass by zero,
without cancelling a physical coefficient. -/
theorem first_two_six_rows (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {z u v k l : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (one : (forwardProfile short).PairAt 1 u v) (dOne : nodes A u≠nodes A v)
    (two : (forwardProfile short).PairAt 2 k l) (dTwo : nodes A k≠nodes A l)
    (tail : Fin 5→Fin (s+1)) (sing : ∀ j,(forwardProfile short).Alone (7-j.val) (tail j)) :
    let X:=fun i=>nodes A (tail i)
    let a:=nodes A k+nodes A l
    let t:=nodes A k*nodes A l
    let mass:=fun i=>b (tail i)*earlyQuartic g a t (X i)
    (∀ j,j≤3→FiveSiteCardinal.moment mass X j=integral (quarticCoeffs g a t) j) ∧
    (∀ j,j≤1→FiveSiteCardinal.moment (fun i=>mass i*ratio g i) X j=0) := by
  let D:=forwardProfile short
  let X:=fun i=>nodes A (tail i)
  let a:=nodes A k+nodes A l
  let t:=nodes A k*nodes A l
  let p:=quarticCoeffs g a t
  obtain ⟨bz,dz,paid⟩:=first_two_factor_col o w low nz hd short src one dOne two dTwo tail sing
  have all:=cover_full o w low nz hd D
  have cut (r : Fin (s+1)→K) (rz : r z=0) (j : ℕ) :
      (∑ i,(r (tail i)*earlyQuartic g a t (X i))*(X i)^j)=
        ∑ i,r i*nodes A i^j*horner (nodes A i) p:=by
    have support : D.Col 3 (fun i=>r i*horner (nodes A i) p):=by
      simpa only [p,quartic_horner] using paid r rz
    simpa only [p,quartic_horner,X] using cut_polynomial_sum all tail sing r p j support
  obtain ⟨_,_,_,rat⟩:=true_five_local_bank o w low nz hd tail sing
  have ann : signedSecond A b∈silentRows A 5:=by rw [←second_combo];exact (term_membership o).2.1
  refine ⟨fun j hj=>?_,fun j hj=>?_⟩
  · exact (cut b bz j).trans (true_integral o.hasQuadratureOrder p (by dsimp [p,quarticCoeffs];omega))
  · change (∑ i,((b (tail i)*earlyQuartic g a t (X i))*ratio g i)*(X i)^j)=0
    have eq:=(cut (signedSecond A b) dz j).trans (silent_horner ann p (by dsimp [p,quarticCoeffs];omega))
    convert eq using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [(rat i).2.2]
    ring

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
