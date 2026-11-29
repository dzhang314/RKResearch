module

public import RKCert.ReviewedNative.DIRK11RealPhysicalMasses

@[expose] public section

/-! The literal physical TiedScalar terms: support, exact deficit
coupling, cubic calibration, and low mass moments. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

open RealInterval.IntegerTrace Polynomial
open Jacobi Jacobi.Reverse13
open scoped Polynomial Matrix BigOperators

private theorem aCap {P Q : ℝ[X]} {n : ℕ} (p : P.natDegree≤n) (q : Q.natDegree≤n) :
    (P+Q).natDegree≤n := (natDegree_add_le _ _).trans (max_le p q)

theorem cubic_cap (a b c d : ℝ) : (Contact.cubic a b c d).natDegree≤3 := by
  unfold Contact.cubic
  refine aCap (aCap (aCap (by simp) ?_) ?_) ?_
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by decide))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)

theorem cubic_natDegree (a b c d : ℝ) (h : d≠0) : (Contact.cubic a b c d).natDegree=3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (cubic_cap _ _ _ _)
  simpa [Contact.cubic,coeff_X_pow,coeff_C_mul] using h

theorem P_cap (x : Contact.Inputs) : (P x).natDegree≤3 := by
  unfold P
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X]
  have e : ((X:ℝ[X])^2+C x.p*X+C (x.p^2/(x.p+6))).natDegree≤2 :=
    aCap (aCap (natDegree_X_pow_le _) ((natDegree_C_mul_le _ _).trans (by simp))) (by simp)
  omega

theorem R_cap (x : Contact.Inputs) : (R x).natDegree≤4 := by
  unfold R S
  exact natDegree_mul_le.trans (by rw [natDegree_X]; have h := cubic_cap (Contact.v65 x) (Contact.v63 x) (Contact.v61 x) 1; omega)

theorem I0 (x : Contact.Inputs) : (deltaSource x).eval 0=0 := by
  rw [delta_eq]
  simp [primitive_at_zero]

theorem δ_cap (x : Contact.Inputs) : (deltaSource x).natDegree≤6 := by
  rw [delta_eq]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (primitive_degree_le _).trans (by have h := R_cap x; omega)
  · have h : ((X:ℝ[X])*R x).natDegree≤5 := natDegree_mul_le.trans (by
      rw [natDegree_X]; have e := R_cap x; omega)
    exact (primitive_degree_le _).trans (by omega)

theorem S_not1 {x : Contact.Inputs} (n : OrdinaryNodes x) : (S x).eval 1≠0 := by
  intro e
  have h : ∀ i : Fin 4, (S x).eval (n.samples i)=0 := by
    intro i
    rcases n.samples_class i with u|u
    · rw [u]; exact e
    · exact u
  have s := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ n.samples_inj.injOn
    (show (S x).degree<(Finset.univ : Finset (Fin 4)).card from by
      rw [S,Finset.card_univ,Fintype.card_fin]
      exact (degree_le_of_natDegree_le (cubic_cap _ _ _ _)).trans_lt (by decide : (3:WithBot ℕ)<4))
    (fun i _ => h i)
  have d : (S x).natDegree=3 := cubic_natDegree _ _ _ _ one_ne_zero
  simpa [s] using d

theorem gamma_degree (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) :
    (Contact.Gamma x).natDegree=3 := cubic_natDegree _ _ _ _ (Contact.Sweep.lead_negative dom).ne

private theorem gammaSites {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (i : Stage) (n5 : i≠5) (n6 : i≠6) (n7 : i≠7) :
    Function.Injective (![xs n 5,xs n 6,xs n 7,xs n i] : Fin 4→ℝ) := by
  have h (j : Stage) (jg : j=5 ∨ j=6 ∨ j=7) (e : i≠j) :
      xs n i≠xs n j := by
    apply clocks_separate n dom
    rcases jg with rfl|rfl|rfl <;> simp [samePair,e]
  have r5 := h 5 (Or.inl rfl) n5
  have r6 := h 6 (Or.inr (Or.inl rfl)) n6
  have r7 := h 7 (Or.inr (Or.inr rfl)) n7
  have e56 := clocks_separate n dom 5 6 (by decide)
  have e57 := clocks_separate n dom 5 7 (by decide)
  have e67 := clocks_separate n dom 6 7 (by decide)
  intro a b e
  fin_cases a <;> fin_cases b <;> first | rfl |
    simp only [Matrix.cons_val_zero',Matrix.cons_val_succ'] at e
    exfalso
    first | exact r5 e | exact r5 e.symm | exact r6 e | exact r6 e.symm | exact r7 e |
      exact r7 e.symm | exact e56 e | exact e56 e.symm | exact e57 e | exact e57 e.symm |
      exact e67 e | exact e67 e.symm

theorem gammaLive_at {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (mark : Contact.value x=0) (i : Stage) (r : i≠5) (s : i≠6) (τ : i≠7) :
    (Contact.Gamma x).eval (xs n i)≠0 := by
  intro e
  obtain ⟨gr,gs,gt⟩ := Contact.Sweep.gamma_roots dom mark
  let v : Fin 4→ℝ := ![xs n 5,xs n 6,xs n 7,xs n i]
  have eq : ∀ j : Fin 4, (Contact.Gamma x).eval (v j)=0 := by
    intro j
    fin_cases j
    · exact gr
    · exact gs
    · exact gt
    · exact e
  have g := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ
    (gammaSites n dom i r s τ).injOn
    (show (Contact.Gamma x).degree<(Finset.univ : Finset (Fin 4)).card by
      rw [Finset.card_univ,Fintype.card_fin]
      exact (degree_le_of_natDegree_le (gamma_degree x dom).le).trans_lt (by decide : (3:WithBot ℕ)<4))
    (fun j _ => eq j)
  have d := gamma_degree x dom
  simpa [g] using d

theorem w_ordinary_eq {x : Contact.Inputs} (n : OrdinaryNodes x) (i : Fin 4) :
    xs n (ord 4 (by decide) i)=n.samples i := by fin_cases i <;> rfl

theorem mass_ordinary {x : Contact.Inputs} (n : OrdinaryNodes x) (i : Fin 4) :
    masses n (ord 4 (by decide) i)=w n (ord 4 (by decide) i)*(polyIn0 x).eval (xs n (ord 4 (by decide) i)) := by
  have e : ord 4 (by decide) i=pure6 ⟨i.val+1,by have := i.isLt; omega⟩ := by
    fin_cases i <;> rfl
  rw [e,mass_pure,←e]
  unfold known
  rw [ite_eq_right (by fin_cases i <;> decide : ord 4 (by decide) i≠8),
    ite_eq_left (by simp only [ord_val]; have := i.isLt; omega)]

theorem mass_zero {x : Contact.Inputs} (n : OrdinaryNodes x) : masses n 0=0 := by
  have e : (0:Stage)=pure6 0 := rfl
  rw [e,mass_pure,←e]
  norm_num [known]

theorem mass_at_a {x : Contact.Inputs} (n : OrdinaryNodes x) : masses n 8=w n 8*aMass x := by
  have e : (8:Stage)=pure6 5 := rfl
  rw [e,mass_pure,←e]
  simp [known]

noncomputable def Γphys (x : Contact.Inputs) := rebase x.z (Contact.Gamma x)
noncomputable def δphys (x : Contact.Inputs) := rebase x.z (deltaSource x)
noncomputable def εphys (x : Contact.Inputs) := Contact.epsilon x/x.z

theorem gamma_physical_degree (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) :
    (Γphys x).natDegree=3 := by
  have h : (C x.z⁻¹*X : ℝ[X]).natDegree=1 := by
    rw [natDegree_C_mul (inv_ne_zero (zpos x dom).ne'),natDegree_X]
  rw [Γphys,rebase,natDegree_comp,gamma_degree _ dom,h,mul_one]

theorem gamma_physical_lead (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) :
    (Γphys x).leadingCoeff≠0 := by
  apply leadingCoeff_ne_zero.mpr
  intro e
  have v := gamma_physical_degree x dom
  simpa [e] using v

theorem delta_physical_derivative (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) (u : ℝ) :
    (derivative (δphys x)).eval (x.z*u)=x.z⁻¹*(derivative (deltaSource x)).eval u := by
  simp only [δphys,rebase,derivative_comp,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,
    mul_one,eval_mul,eval_C]
  rw [show ((deltaSource x).derivative.comp (C x.z⁻¹*X)).eval (x.z*u)=
    (deltaSource x).derivative.eval u from rebase_eval _ (zpos x dom).ne' _ _]

theorem radau_clock (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) (v : ℝ) :
    x.z*revRadau x v=1-leg x*v := by
  rw [revRadau,mul_comm,div_mul_cancel₀ _ (zpos x dom).ne']

private theorem ordinary_coupled {x : Contact.Inputs} (n : OrdinaryNodes x)
    (dom : Contact.Sweep.Domain x) (i : Fin 4) :
    let j := ord 4 (by decide) i
    masses n j*(Contact.Gamma x).eval (xs n j) =
      w n j*((deltaSource x).eval (xs n j)-Contact.epsilon x*(hclock x.z).eval (xs n j)) := by
  let j := ord 4 (by decide) i
  have h := gamma_coupling x dom (xs n j) (by rw [w_ordinary_eq]; exact n.samples_class i)
  rw [←pg_at,←delta_eq,←hclock_eval] at h
  dsimp only
  rw [mass_ordinary n i,mul_assoc,h]

theorem base_coupled {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (mark : Contact.value x=0) (i : Stage) (n9 : i≠9) (n10 : i≠10) (n12 : i≠12) :
    masses n i*(Contact.Gamma x).eval (xs n i) =
      w n i*((deltaSource x).eval (xs n i)-Contact.epsilon x*(hclock x.z).eval (xs n i)) := by
  obtain ⟨gr,gs,gt⟩ := Contact.Sweep.gamma_roots dom mark
  have wa : masses n 8*(Contact.Gamma x).eval x.a =
      w n 8*((deltaSource x).eval x.a-Contact.epsilon x*(hclock x.z).eval x.a) := by
    have ga : (Contact.Gamma x).eval x.a≠0 :=
      gammaLive_at n dom mark 8 (by decide) (by decide) (by decide)
    rw [mass_at_a,mul_assoc,aMass,div_mul_cancel₀ _ ga]
  fin_cases i
  · change masses n 0*(Contact.Gamma x).eval 0=w n 0*((deltaSource x).eval 0-Contact.epsilon x*(hclock x.z).eval 0)
    rw [mass_zero,I0,hclock_eval]
    ring
  · exact ordinary_coupled n dom 0
  · exact ordinary_coupled n dom 1
  · exact ordinary_coupled n dom 2
  · exact ordinary_coupled n dom 3
  · change masses n 5*(Contact.Gamma x).eval x.r=w n 5*_
    rw [gr,show w n 5=0 from w_ghost n 0,zero_mul,mul_zero]
  · change masses n 6*(Contact.Gamma x).eval (Contact.secondRootClock x)=w n 6*_
    rw [gs,show w n 6=0 from w_ghost n 1,zero_mul,mul_zero]
  · change masses n 7*(Contact.Gamma x).eval (Contact.thirdRootClock x)=w n 7*_
    rw [gt,show w n 7=0 from w_ghost n 2,zero_mul,mul_zero]
  · exact wa
  · exact (n9 rfl).elim
  · exact (n10 rfl).elim
  · change masses n 11*_ = w n 11*_
    rw [mass_dirty,w_dirty,zero_mul,zero_mul]
  · exact (n12 rfl).elim

/-- The scalar inputs of the final exact-order checker are paid by
the actual coupled chart. The only separate units are the weights
and ghost masses, recorded by MassLive. -/
theorem tied_scalar {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (mark : Contact.value x=0) (live : MassLive n) :
    TiedScalar (w n) (masses n) (ts n) 12 (massGeometry n dom live)
      (stageA x) ξ υ (Γphys x).leadingCoeff (εphys x) (Γphys x) (δphys x) := by
  have nz := (zpos x dom).ne'
  have ec (u : ℝ) : (δphys x-εphys x • (X*J4)).eval (x.z*u)=
      (deltaSource x).eval u-Contact.epsilon x*(hclock x.z).eval u := by
    rw [δphys,eval_sub,eval_smul,rebase_eval x.z nz,←hclock_physical]
    simp only [εphys,smul_eq_mul]
    rw [←mul_assoc,div_mul_cancel₀ _ nz]
  have dc : (δphys x).natDegree≤6 := (rebase_cap _ _).trans (δ_cap _)
  have zg : stageA x≠1 := by
    unfold stageA
    obtain ⟨lo,hi⟩ := a_actual_bounds x dom
    have m := mul_lt_mul (z_small x dom).2 hi.le (by linarith) (by norm_num : (0:ℝ)≤451/1000)
    linarith
  have gx : ts n 9=1-(1-stageA x)*ξ := radau_clock x dom ξ
  have gy : ts n 10=1-(1-stageA x)*υ := radau_clock x dom υ
  have b0 : w n 11=0 := w_dirty n
  refine ⟨zg,gamma_physical_lead x dom,⟨gamma_physical_degree x dom,rfl⟩,dc,
    (natDegree_derivative_le _).trans (by omega),?_,?_,?_,?_,?_,?_,?_,ghost_low n dom⟩
  · have h := rebase_eval x.z nz (deltaSource x) 0
    rw [mul_zero,I0] at h
    exact h
  · intro i ne
    change i≠9 at ne
    exact physical_clocks_separate n dom i 9 (by simpa [samePair] using ne)
  · intro i ne
    change i≠10 at ne
    exact physical_clocks_separate n dom i 10 (by simpa [samePair] using ne)
  · intro i
    rcases cover_indices i with rfl | rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact Or.inr (Or.inr (Or.inl (origin_one n dom)))
    · exact Or.inl b0
    · have s0 : (derivative (δphys x)).eval (ts n 0)=0 := by
        change (derivative (δphys x)).eval (x.z*0)=0
        rw [delta_physical_derivative x dom,delta_derivative]
        simp [R]
      have s4 : (derivative (δphys x)).eval (ts n 4)=0 := by
        change (derivative (δphys x)).eval (x.z*1)=0
        rw [delta_physical_derivative x dom,delta_derivative]
        simp
      have atRoot (u : ℝ) (h : (S x).eval u=0) :
          (derivative (δphys x)).eval (x.z*u)=0 := by
        rw [delta_physical_derivative x dom,delta_derivative]
        simp [R,h]
      fin_cases j
      · exact Or.inr (Or.inr (Or.inr s0))
      · exact Or.inr (Or.inr (Or.inr (atRoot n.j n.Sj)))
      · exact Or.inr (Or.inr (Or.inr (atRoot n.k n.Sk)))
      · exact Or.inr (Or.inr (Or.inr (atRoot n.l n.Sl)))
      · exact Or.inr (Or.inr (Or.inr s4))
      · exact Or.inr (Or.inl rfl)
    · exact Or.inl (w_ghost n j)
  · intro i
    by_cases h9 : i=9
    · subst i
      have d9 : (radauPair (stageA x) ξ υ).eval (ts n 9)=0 := by
        rw [gx]; simp [radauPair]
      rw [d9,mul_zero,zero_mul]
    by_cases h10 : i=10
    · subst i
      have d10 : (radauPair (stageA x) ξ υ).eval (ts n 10)=0 := by
        rw [gy]; simp [radauPair]
      rw [d10,mul_zero,zero_mul]
    by_cases h12 : i=12
    · subst i
      rw [origin_one n dom,sub_self,mul_zero]
    change (masses n i*(Γphys x).eval (x.z*xs n i)-w n i*(δphys x-εphys x • (X*J4)).eval (x.z*xs n i))*_*_=0
    rw [Γphys,rebase_eval x.z nz,ec,base_coupled n dom mark i h9 h10 h12,sub_self,zero_mul,zero_mul]
  · intro j j3 j4
    obtain ⟨gr,gs,gt⟩ := Contact.Sweep.gamma_roots dom mark
    change (Γphys x).eval (x.z*xs n (ghosts j))=0
    rw [Γphys,rebase_eval x.z nz]
    fin_cases j
    · exact gr
    · exact gs
    · exact gt
    · exact (j3 rfl).elim
    · exact (j4 rfl).elim
  · change (Γphys x).eval (x.z*xs n 9)≠0
    rw [Γphys,rebase_eval x.z nz]
    exact gammaLive_at n dom mark 9 (by decide) (by decide) (by decide)

end RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.tied_scalar
