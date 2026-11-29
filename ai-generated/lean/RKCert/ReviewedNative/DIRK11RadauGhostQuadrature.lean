module

public import RKCert.ReviewedNative.DIRK11GhostMoments

@[expose] public section

/-! The two extra ghost moments of the actual normalized K3 construction.
The assumptions are the pure quadrature, six lower ghost moments, and
the scalar support/read identities used by the square builder. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open Polynomial
open scoped Polynomial Matrix

variable {K : Type*} [Field K] [CharZero K]

noncomputable def anchored (f : K[X]) : K[X] := primitive f - C ((primitive f).eval 1)

theorem anchored_derivative (f : K[X]) : derivative (anchored f)=f := by
  simp [anchored,derivative_primitive]

omit [CharZero K] in
theorem anchored_one (f : K[X]) : (anchored f).eval 1=0 := by
  simp [anchored]

theorem anchored_degree (f : K[X]) : (anchored f).natDegree ≤ f.natDegree+1 :=
  (natDegree_sub_le _ _).trans (max_le (primitive_degree_le f) (by simp))

/-- Exact affine change of variable for anchored polynomial integrals. -/
theorem anchored_at (f : K[X]) (a : K) :
    (anchored f).eval a =
      (a-1)*integral01 (f.comp (1+C (a-1)*X)) := by
  let ell : K[X] := 1+C (a-1)*X
  have d : derivative ell = C (a-1) := by simp [ell,derivative_mul]
  have el0 : ell.eval 0=1 := by simp [ell]
  have el1 : ell.eval 1=a := by simp [ell]
  have h := integral01_derivative ((anchored f).comp ell)
  rw [derivative_comp,anchored_derivative,d,eval_comp,eval_comp,el0,el1,anchored_one,sub_zero] at h
  rw [←smul_eq_C_mul,map_smul,smul_eq_mul] at h
  exact h.symm

/-- The two unweighted forward Radau clocks, expressed in the reverse
scaled variable U=zX with origin at one and left endpoint a. -/
noncomputable def radauPair (a x y : K) : K[X] :=
  (X-C (1-(1-a)*x))*(X-C (1-(1-a)*y))

/-- Quartic anchored Radau extension: both endpoints annihilate the
anchored primitive of a ghost quotient multiplier. -/
theorem radau_anchored_zero (a x y : K) (sum : x+y=6/5) (prod : x*y=3/10)
    (h : K[X]) (dh : h.natDegree<2) :
    (anchored (radauPair a x y * (X-1) * h)).eval a=0 := by
  let l : K[X] := 1+C (a-1)*X
  let k : K := 1-a
  have nd : l.natDegree≤1 := by
    exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hd : (h.comp l).natDegree<2 :=
    natDegree_comp_le.trans_lt (by
      calc
        h.natDegree*l.natDegree ≤ h.natDegree*1 := Nat.mul_le_mul_left _ nd
        _ < 2 := by simpa only [Nat.mul_one] using dh)
  have sumC : C x+C y = (C (6/5) : K[X]) := by rw [←C_add,sum]
  have prodC : C x*C y = (C (3/10) : K[X]) := by rw [←C_mul,prod]
  have cp : (radauPair a x y * (X-1) * h).comp l =
      C (-k^3/10)*(X*(C 10*X^2-C 12*X+C 3)*(h.comp l)) := by
    simp only [radauPair,mul_comp,sub_comp,X_comp,C_comp,one_comp,l]
    have c1 : C (a-1) = -C k := by simp [k]
    have c (v : K) : C (1-(1-a)*v) = 1-C k*C v := by simp [k]
    rw [c x,c y,c1]
    have e : (1 + -C k * X - (1-C k*C x))*(1 + -C k * X - (1-C k*C y)) =
        C k^2*(X^2-(C x+C y)*X+C x*C y) := by ring
    rw [e,sumC,prodC]
    have D : (C (1/10:K))*(C 10*X^2-C 12*X+C 3) =
        (X^2-C (6/5)*X+C (3/10) : K[X]) := by
      calc
        _ = (C (1/10:K)*C 10)*X^2-(C (1/10:K)*C 12)*X+(C (1/10:K)*C 3) := by ring
        _ = _ := by simp only [← C_mul]; norm_num
    have EE : C (-k^3/10)=-(C k)^3*C (1/10:K) := by
      rw [←map_pow,← map_neg,← C_mul]
      congr 1
      ring
    rw [←D,EE]
    ring
  rw [anchored_at]
  change (a-1)*integral01 ((radauPair a x y * (X-1) * h).comp l)=0
  rw [cp,←smul_eq_C_mul,map_smul,radauOrthogonal _ hd,smul_zero,mul_zero]

/-- Concrete form of the normalized seven pure masses and six unknown
ghost/endpoint masses in the K3 reconstruction. The sixth small
linear solve is still an input, but the seventh and eighth ghost
conditions are derived here by exact integration. -/
theorem eight_ghost_moments
    {ι : Type*} [Fintype ι] (b g t : ι→K)
    (a x y gamma eps : K) (Γ δ : K[X])
    (gammaLive : gamma≠0)
    (dom : δ.natDegree≤6) (der : (derivative δ).natDegree≤5)
    (delta0 : δ.eval 0=0)
    (radauSum : x+y=6/5) (radauProd : x*y=3/10)
    (Γlead : Γ.natDegree=3 ∧ Γ.leadingCoeff=gamma)
    (pure : ∀ q : K[X], q.natDegree≤10 → quad b t q=integral01 q)
    (locations : ∀ i, b i=0 ∨ t i=a ∨ t i=1 ∨ (derivative δ).eval (t i)=0)
    (coupled : ∀ i, (g i*Γ.eval (t i)-b i*(δ-eps • (X*J4)).eval (t i)) *
      (radauPair a x y).eval (t i)*(t i-1)=0)
    (small : ∀ k<6, quad g t (X^k)=0)
    (q : K[X]) (hq : q.natDegree≤7) :
    quad g t q=0 := by
  let Q := radauPair a x y
  let Ω := C gamma⁻¹ * (Γ*Q*(X-1))
  have qm : Q.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have qd : Q.natDegree=2 := by
    unfold Q radauPair
    rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C]
  have nm : (X-1 : K[X]).Monic := by simpa using monic_X_sub_C (1:K)
  have nd : (X-1 : K[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:K)
  have gn : Γ≠0 := by intro h; simp [h] at Γlead
  have mon : Ω.Monic := by
    unfold Ω Monic
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,leadingCoeff_mul,Γlead.2,qm,nm]
    simp [gammaLive]
  have deg : Ω.natDegree=6 := by
    unfold Ω
    rw [natDegree_C_mul (inv_ne_zero gammaLive),
      natDegree_mul (mul_ne_zero gn qm.ne_zero) nm.ne_zero,
      natDegree_mul gn qm.ne_zero,Γlead.1,qd,nd]
  apply ghost_eight_of_quotients g t Ω mon deg small ?_ q hq
  intro k hk
  let h : K[X] := X^k
  have hd : h.natDegree<2 := by simpa only [h,natDegree_X_pow] using hk
  let f := Q*(X-1)*h
  let G := anchored f
  have ac : G.eval a=0 := radau_anchored_zero a x y radauSum radauProd h hd
  have oc : G.eval 1=0 := anchored_one f
  have fd : f.natDegree≤4 := natDegree_mul_le.trans (by
    have bh : (Q*(X-1)).natDegree≤3 := natDegree_mul_le.trans (by rw [qd,nd])
    omega)
  have Gd : G.natDegree≤5 := (anchored_degree f).trans (by omega)
  have gh : integral01 (derivative δ*G)=0 := by
    rw [← pure _ (natDegree_mul_le.trans (by omega)),quad_apply]
    apply Finset.sum_eq_zero
    intro i _
    rcases locations i with w | t0 | t1 | v
    · simp [w]
    · simp [t0,ac]
    · simp [t1,oc]
    · simp [v]
  have δf : integral01 (δ*f)=0 := by
    have htop := by_parts δ G
    rw [anchored_derivative,oc,delta0,gh,mul_zero,zero_mul,sub_zero,sub_zero] at htop
    exact htop
  have Jf : integral01 ((X*J4 : K[X])*f)=0 := by
    have degree : (Q*h).natDegree<4 := natDegree_mul_le.trans_lt (by omega)
    have e : (X*J4 : K[X])*f = -(J4*weight*(Q*h)) := by
      unfold f weight
      ring
    rw [e,map_neg,J4_orthogonal _ degree,neg_zero]
  have defh : integral01 ((δ-eps • (X*J4))*f)=0 := by
    rw [sub_mul,smul_mul_assoc,map_sub,map_smul,δf,Jf,smul_zero,sub_zero]
  have dd : ((δ-eps • (X*J4))*f).natDegree≤10 := by
    have j4 : (J4 : K[X]).natDegree≤4 := by
      unfold J4
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have := i.isLt; omega))
    have hh : (X*J4 : K[X]).natDegree≤5 := natDegree_mul_le.trans (by simp; omega)
    have e : (δ-eps • (X*J4)).natDegree≤6 := (natDegree_sub_le _ _).trans
      (max_le dom (by rw [smul_eq_C_mul]; exact (natDegree_C_mul_le _ _).trans (by omega)))
    exact natDegree_mul_le.trans (by omega)
  have side : quad b t ((δ-eps • (X*J4))*f)=0 := (pure _ dd).trans defh
  have eq : quad g t (Ω*h) = gamma⁻¹ * quad b t ((δ-eps • (X*J4))*f) := by
    simp only [quad_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have zz := coupled i
    simp only [sub_mul,sub_eq_zero] at zz
    simp only [Ω,f,Q,eval_mul,eval_C]
    simp only [show (X-1 : K[X]).eval (t i)=t i-1 by simp]
    calc
      _ = gamma⁻¹ * (g i * Γ.eval (t i) * (radauPair a x y).eval (t i) * (t i-1))*h.eval (t i) := by ring
      _ = _ := by rw [zz]; ring
  rw [←show h=X^k from rfl,eq,side,mul_zero]


/-- General transposed moment solution, used for the six unknown
ghost/endpoint masses. The prescribed known masses outside these
six slots are untouched. -/
noncomputable def solveMoments {n : ℕ} (x m : Fin n→K) : Fin n→K :=
  (Matrix.vandermonde x).transpose⁻¹ *ᵥ m

omit [CharZero K] in
theorem solveMoments_spec {n : ℕ} (t m : Fin n→K) (inj : Function.Injective t) (k : Fin n) :
    (∑ i, solveMoments t m i * t i^(k:ℕ))=m k := by
  let V := (Matrix.vandermonde t).transpose
  have hu : IsUnit V.det := by
    rw [show V.det=(Matrix.vandermonde t).det from Matrix.det_transpose _]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  have h : V *ᵥ solveMoments t m = m := by
    change V *ᵥ (V⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]
  simpa only [Matrix.mulVec_apply_eq_sum,Matrix.transpose_apply,Matrix.vandermonde_apply,
    mul_comm,V] using congrFun h k

noncomputable def place {ι : Type*} {n : ℕ} (s : Fin n ↪ ι) (u : Fin n→K) (i : ι) : K := by
  classical exact if h : i∈Set.range s then u h.choose else 0

omit [CharZero K] in
theorem place_on {ι : Type*} {n : ℕ} (s : Fin n ↪ ι) (u : Fin n→K) (j : Fin n) :
    place s u (s j)=u j := by
  classical
  let h : s j∈Set.range s := ⟨j,rfl⟩
  rw [place,dite_eq_left h,s.injective h.choose_spec]

omit [CharZero K] in
theorem place_off {ι : Type*} {n : ℕ} (s : Fin n ↪ ι) (u : Fin n→K)
    (i : ι) (hi : i∉Set.range s) : place s u i=0 := by
  classical rw [place,dite_eq_right hi]

noncomputable def ghostSolve {ι : Type*} [Fintype ι] (s : Fin 6 ↪ ι) (known t : ι→K) : ι→K :=
  known + place s (solveMoments (t∘s) fun k => -quad known t (X^(k:ℕ)))

omit [CharZero K] in
/-- Constructs all six low reads without assuming normalized unknown
masses in the prefix. On the construction's six slots the original
known vector is zero, so this is exactly its square solve. -/
theorem ghostSolve_spec {ι : Type*} [Fintype ι] (s : Fin 6 ↪ ι) (known t : ι→K)
    (inj : Function.Injective (t∘s)) (k : ℕ) (hk : k<6) :
    quad (ghostSolve s known t) t (X^k)=0 := by
  classical
  let u := solveMoments (t∘s) (fun j => -quad known t (X^(j:ℕ)))
  have zero : quad (place s u) t (X^k) = -quad known t (X^k) := by
    rw [quad_apply]
    calc
      _ = ∑ i ∈ Finset.univ.map s, place s u i * (X^k).eval (t i) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        rw [place_off s u i (fun ⟨j,hj⟩ =>
          hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)),zero_mul]
      _ = ∑ i : Fin 6, u i * (t∘s) i^k := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i _
        rw [place_on,eval_pow,eval_X]
        rfl
      _ = _ := solveMoments_spec _ _ inj ⟨k,hk⟩
  have add : quad (ghostSolve s known t) t (X^k) =
      quad known t (X^k)+quad (place s u) t (X^k) := by
    simp only [ghostSolve,quad_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib,u]
  rw [add,zero,add_neg_cancel]

end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.eight_ghost_moments
#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.ghostSolve_spec
