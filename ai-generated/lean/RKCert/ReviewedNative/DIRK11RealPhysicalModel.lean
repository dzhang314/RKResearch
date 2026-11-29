module

public import RKCert.ReviewedNative.DIRK11RealPhysicalScalar

@[expose] public section

/-! Actual tied-Radau shape, signed source targets, and their low
compatibility proofs on the physical clocks. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

open RealInterval.IntegerTrace Polynomial
open Jacobi Jacobi.Reverse13
open scoped Polynomial Matrix BigOperators

noncomputable def legX (x : Contact.Inputs) := leg x/x.z

noncomputable def aTap (x : Contact.Inputs) (i : Stage) :=
  if i=9 then legX x*radauTap ξ υ
  else if i=10 then legX x*radauTap υ ξ
  else if i=12 then legX x/9 else 0

theorem aTap_early (x : Contact.Inputs) (i : Stage) (h : i.val<8) : aTap x i=0 := by
  have n9 : i≠9 := fun e => by rw [e] at h; omega
  have n10 : i≠10 := fun e => by rw [e] at h; omega
  have n12 : i≠12 := fun e => by rw [e] at h; omega
  simp [aTap,n9,n10,n12]

theorem ordinary_pg_live {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x) (i : Fin 4) :
    (polyIn0 x).eval (xs n (ord 4 (by decide) i))≠0 := by
  rw [w_ordinary_eq n i,pg_at]
  apply pg_live x dom _
  rw [modulus_at]
  rcases n.samples_class i with h|h
  · rw [h,sub_self,zero_mul]
  · rw [h,mul_zero]

theorem pure_ord_index (i : Fin 4) :
    pure6 ⟨i.val+1, by have := i.isLt; omega⟩=ord 4 (by decide) i := by fin_cases i <;> rfl

noncomputable def weightedChart {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (live : MassLive n) : WeightedChart where
  x := xs n
  b := w n
  g := masses n
  aTap := aTap x
  origin0 := rfl
  g0 := mass_zero n
  b0 := live.bLive 0
  earlyG i := by
    let j : Fin 4 := ⟨i.val,i.isLt.trans (by decide : 3<4)⟩
    change masses n (ord 4 (by decide) j)≠0
    rw [mass_ordinary]
    exact mul_ne_zero
      (by rw [←pure_ord_index j]; exact live.bLive _) (ordinary_pg_live n dom j)
  ordinaryB i := by rw [←pure_ord_index i]; exact live.bLive _
  ordinaryX i := by rw [w_ordinary_eq]; exact n.samples_nonzero i
  ordinaryGap := by
    intro i j h
    change xs n (ord 4 (by decide) i)=xs n (ord 4 (by decide) j) at h
    rw [w_ordinary_eq,w_ordinary_eq] at h
    exact n.samples_inj h
  tapEarly := aTap_early x

theorem K_cap (x : Contact.Inputs) : (Ksource x).natDegree≤2 := by
  unfold Ksource
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)


theorem fourth_source_actual {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (live : MassLive n) (cond : (RootPrefix.PZA x.z x.a).eval x.p=0) :
    let C := weightedChart n dom live
    C.skeleton 4 4=0 ∧ ∀ i : Stage, i.val<8 → w n i=0 →
      C.skeleton i 4*(w n 4*(R x).eval 1)=masses n i*(Ksource x).eval (xs n i) := by
  let C := weightedChart n dom live
  have r0 : (R x).eval (C.x 0)=0 := by change (R x).eval 0=0; simp [R]
  have init (i : Fin 3) : (R x).eval (C.x (ord 3 (by decide) i))=0 := by
    fin_cases i
    · change (R x).eval n.j=0; simp [R,n.Sj]
    · change (R x).eval n.k=0; simp [R,n.Sk]
    · change (R x).eval n.l=0; simp [R,n.Sl]
  have r4 : (R x).eval (C.x 4)≠0 := by
    change (R x).eval 1≠0
    simpa [R] using S_not1 n
  have eq (i : Fin 4) :
      let j := ord 4 (by decide) i
      C.b j*(primitive (R x)).eval (C.x j)+C.g j*(Ksource x).eval (C.x j)=0 := by
    dsimp only
    let j := ord 4 (by decide) i
    let u := xs n j
    have k : (Ksource x).eval u*(polyIn0 x).eval u=-(primitive (R x)).eval u := by
      have h : u=n.samples i := w_ordinary_eq n i
      rw [h]
      exact (ordinary_actual x dom cond (n.samples i) (n.samples_class i)).2.2
    change w n j*(primitive (R x)).eval u+masses n j*(Ksource x).eval u=0
    have m : masses n j=w n j*(polyIn0 x).eval u := mass_ordinary n i
    rw [m]
    calc
      _ = w n j*((primitive (R x)).eval u+(Ksource x).eval u*(polyIn0 x).eval u) := by ring
      _ = _ := by rw [k,add_neg_cancel,mul_zero]
  exact C.fourth_actual (R x) (Ksource x) (R_cap x) (K_cap x) r0 init r4 eq

noncomputable def hmass {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x) (live : MassLive n) : Vec :=
  (massGeometry n dom live).barycentric

noncomputable def β {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x) (live : MassLive n) :=
  legX x*earlyYDirt υ/(hmass n dom live 10)

noncomputable def fixed {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (live : MassLive n) (i : Stage) : Vec :=
  if i=9 then unit 9 (legX x*(1-ξ))
  else if i=10 then unit 9 (legX x*earlyXY ξ υ)+unit 10 (legX x*earlyYSelf υ)
  else if i=11 then β n dom live • hmass n dom live+unit 11 (legX x/2)
  else if i=12 then unit 11 (legX x/2) else 0

noncomputable def base {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (live : MassLive n) : Matrix Stage Stage ℝ :=
  fun i => (weightedChart n dom live).skeleton i+fixed n dom live i

theorem base_early {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (live : MassLive n) (i : Stage) (h : i.val<9) :
    base n dom live i=(weightedChart n dom live).skeleton i := by
  have n9 : i≠9 := fun e => by rw [e] at h; omega
  have n10 : i≠10 := fun e => by rw [e] at h; omega
  have n11 : i≠11 := fun e => by rw [e] at h; omega
  have n12 : i≠12 := fun e => by rw [e] at h; omega
  simp [base,fixed,n9,n10,n11,n12]

noncomputable def Vvec {x : Contact.Inputs} (n : OrdinaryNodes x) : Vec :=
  masses n-w n*nodal (xs n) (P x)

theorem V_at_ghost {x : Contact.Inputs} (n : OrdinaryNodes x) (j : Fin 5) :
    Vvec n (ghosts j)=masses n (ghosts j) := by
  simp [Vvec,w_ghost]

theorem V_at_dirty {x : Contact.Inputs} (n : OrdinaryNodes x) :
    Vvec n 11=0 := by
  simp [Vvec,mass_dirty,w_dirty]

noncomputable def vSource (x : Contact.Inputs) : Fin 3→ℝ[X] :=
  ![B x,X*B x-Csource x,Lambda x]

noncomputable def vν (x : Contact.Inputs) (k : Fin 3) : ℝ :=
  if k=2 then nu x else 0

noncomputable def vTarget {x : Contact.Inputs} (n : OrdinaryNodes x) (i : Stage) (k : Fin 3) :=
  masses n i*(vSource x k).eval (xs n i)-w n i*(primitive (P x*X^(k:ℕ))).eval (xs n i)+
    vν x k*w n i*(hclock x.z).eval (xs n i)

theorem target_at_ghost {x : Contact.Inputs} (n : OrdinaryNodes x) (j : Fin 5) (k : Fin 3) :
    vTarget n (ghosts j) k=masses n (ghosts j)*(vSource x k).eval (xs n (ghosts j)) := by
  simp [vTarget,w_ghost]

theorem V_at_small {x : Contact.Inputs} (n : OrdinaryNodes x) (j : Stage) (h : j.val<4) : Vvec n j=0 := by
  have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by
    have : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
    rcases this with h|h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have v (i : Fin 4) (h : (S x).eval (xs n (ord 4 (by decide) i))=0) :
      Vvec n (ord 4 (by decide) i)=0 := by
    simp only [Vvec,Pi.sub_apply,Pi.mul_apply,nodal,mass_ordinary,pg_at,h,mul_zero,add_zero,sub_self]
  rcases e with rfl|rfl|rfl|rfl
  · change masses n 0-w n 0*(P x).eval 0=0
    rw [mass_zero]
    simp [P]
  · exact v 0 n.Sj
  · exact v 1 n.Sk
  · exact v 2 n.Sl

theorem target_at_ordinary {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (cond : (RootPrefix.PZA x.z x.a).eval x.p=0) (i : Fin 4) (k : Fin 3) :
    vTarget n (ord 4 (by decide) i) k=0 := by
  let j := ord 4 (by decide) i
  let u := xs n j
  have samp : u=1 ∨ (S x).eval u=0 := by
    change xs n (ord 4 (by decide) i)=1 ∨ (S x).eval (xs n (ord 4 (by decide) i))=0
    rw [w_ordinary_eq]; exact n.samples_class i
  obtain ⟨p0,p1,p2⟩ := ordinary_V_zero x d cond u (w n j) samp
  change masses n j*(vSource x k).eval u-w n j*(primitive (P x*X^(k:ℕ))).eval u+
    vν x k*w n j*(hclock x.z).eval u=0
  have en : masses n j=w n j*(polyIn0 x).eval u := mass_ordinary n i
  rw [en]
  have h : (hSource x).eval u=(hclock x.z).eval u := by
    rw [hclock_eval]
    simp [hSource,Jacobi.J4,Jacobi.coeff4,Fin.sum_univ_succ,extra4,
      Contact.v140,Contact.v141,Contact.v142,Contact.v143,
      Contact.v0,Contact.v4,Contact.v6,Contact.v9,Contact.v12,Contact.v15,
      Contact.v33,Contact.v39,Contact.v45]
    ring
  fin_cases k
  · simpa [vSource,vν] using p0
  · simpa [vSource,vν,mul_comm (P x) X] using p1
  · rw [h] at p2
    simpa [vSource,vν,mul_comm (P x) (X^2)] using p2

theorem v4_value {x : Contact.Inputs} (n : OrdinaryNodes x) :
    Vvec n 4=kappa x*(w n 4*(R x).eval 1) := by
  have e : masses n 4=w n 4*(polyIn0 x).eval 1 := mass_ordinary n 3
  change masses n 4-w n 4*(P x).eval 1=_
  rw [e,pg_at]
  simp only [R,eval_mul,eval_X,one_mul]
  ring

theorem base_short_read {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (live : MassLive n) (cond : (RootPrefix.PZA x.z x.a).eval x.p=0) (i : Stage)
    (hi : i.val<8) (bw : w n i=0) (k : ℕ) :
    dot (base n dom live i) (power (Vvec n) (xs n) k) =
      masses n i*(kappa x*(Ksource x).eval (xs n i)) := by
  let C := weightedChart n dom live
  rw [base_early n dom live i (hi.trans (by decide))]
  have e : dot (C.skeleton i) (power (Vvec n) (xs n) k)=C.skeleton i 4*Vvec n 4 := by
    unfold dot
    rw [Finset.sum_eq_single (4:Stage)]
    · change C.skeleton i 4*(Vvec n 4*1^k)=_
      simp
    · intro j _ nj
      change C.skeleton i j*(Vvec n j*(xs n j)^k)=0
      by_cases h : j.val<4
      · rw [V_at_small n j h,zero_mul,mul_zero]
      have j4 : 4<j.val := by
        have n4 : j.val≠4 := fun e => nj (Fin.ext e)
        omega
      by_cases e : j=8
      · subst j; rw [C.skeleton_at_a,C.tapEarly i hi,zero_mul]
      · rw [C.skeleton_off i j (fun z => by rw [z] at j4; omega) j4 e,zero_mul]
    · simp
  rw [e,v4_value]
  calc
    _ = kappa x*(C.skeleton i 4*(w n 4*(R x).eval 1)) := by ring
    _ = _ := by rw [(fourth_source_actual n dom live cond).2 i hi bw]; ring

end RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.base_short_read
