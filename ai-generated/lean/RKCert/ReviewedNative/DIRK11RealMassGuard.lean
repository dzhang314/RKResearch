module

public import RKCert.ReviewedNative.DIRK11RealMassInterval

@[expose] public section

/-! The exact literal support units, computed on the same real
contact and the same seven- and six-node cardinal expressions. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.MassInterval

open RealInterval.IntegerTrace Polynomial
open Jacobi Reverse13
open scoped Polynomial Matrix BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def liftBox (b : Box) : QB := ⟨b.lo/(scale:ℚ),b.hi/(scale:ℚ)⟩

theorem lift_sound (b : Box) (u : ℝ) (h : b.covers u) : (liftBox b).mem u := by
  simpa [liftBox,RealInterval.Box.mem,Box.lowerPoint,Box.upperPoint]
    using (b.covers_iff _).1 h

def sqrtQ : QB := ⟨2449489742783/1000000000000,2449489742784/1000000000000⟩

theorem sqrt_cover : sqrtQ.mem (Real.sqrt 6) := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  have h := Real.sqrt_nonneg (6:ℝ)
  simp only [sqrtQ,RealInterval.Box.mem,Rat.cast_div,Rat.cast_ofNat]
  constructor
  · by_contra! t
    have m := mul_nonneg (sub_nonneg.mpr t.le)
      (show (0:ℝ)≤2449489742783/1000000000000+Real.sqrt 6 by linarith)
    nlinarith only [e,m]
  · by_contra! t
    have m := mul_nonneg (sub_nonneg.mpr t.le)
      (show (0:ℝ)≤Real.sqrt 6+2449489742784/1000000000000 by linarith)
    nlinarith only [e,m]

def sourceBoxes : Fin 18→QB :=
  ![liftBox Contact.Sweep.b0,liftBox Contact.Sweep.b1,liftBox Contact.Sweep.b2,
    liftBox Contact.Sweep.b3,liftBox Contact.Sweep.b130,liftBox OrdinaryBounds.JBox,
    liftBox OrdinaryBounds.KBox,liftBox OrdinaryBounds.LBox,sqrtQ,
    liftBox Contact.Sweep.b65,liftBox Contact.Sweep.b63,liftBox Contact.Sweep.b61,
    liftBox Contact.Sweep.b133,liftBox Contact.Sweep.b480,liftBox Contact.Sweep.b489,
    liftBox Contact.Sweep.b490,liftBox Contact.Sweep.b491,liftBox Contact.Sweep.b492]

noncomputable def srcVal {x : Contact.Inputs} (n : OrdinaryNodes x) : Fin 18→ℝ :=
  ![x.z,x.a,x.p,x.r,Contact.secondRootClock x,n.j,n.k,n.l,Real.sqrt 6,
    Contact.v65 x,Contact.v63 x,Contact.v61 x,Contact.v133 x,Contact.v480 x,
    Contact.v489 x,Contact.v490 x,Contact.v491 x,Contact.v492 x]

theorem source_cov {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (i : Fin 18) : (sourceBoxes i).mem (srcVal n i) := by
  fin_cases i
  · exact lift_sound _ _ d.z
  · exact lift_sound _ _ d.a
  · exact lift_sound _ _ d.p
  · exact lift_sound _ _ d.r
  · exact lift_sound _ _ (Contact.Sweep.covered130 d)
  · exact lift_sound _ _ n.jBox
  · exact lift_sound _ _ n.kBox
  · exact lift_sound _ _ n.lBox
  · exact sqrt_cover
  · exact lift_sound _ _ (Contact.Sweep.covered65 d)
  · exact lift_sound _ _ (Contact.Sweep.covered63 d)
  · exact lift_sound _ _ (Contact.Sweep.covered61 d)
  · exact lift_sound _ _ (Contact.Sweep.covered133 d)
  · exact lift_sound _ _ (Contact.Sweep.covered480 d)
  · exact lift_sound _ _ (Contact.Sweep.covered489 d)
  · exact lift_sound _ _ (Contact.Sweep.covered490 d)
  · exact lift_sound _ _ (Contact.Sweep.covered491 d)
  · exact lift_sound _ _ (Contact.Sweep.covered492 d)

def baseBoxes (k : ℕ) : Option QB := if h : k<18 then some (sourceBoxes ⟨k,h⟩) else none

noncomputable def values {x : Contact.Inputs} (n : OrdinaryNodes x) (k : ℕ) : ℝ :=
  if h : k<18 then srcVal n ⟨k,h⟩
  else if h : k-18<6 then w n (pure6 ⟨k-18,h⟩) else 0

theorem basic_value {x : Contact.Inputs} (n : OrdinaryNodes x) (i : Fin 18) :
    values n i.val=srcVal n i := by rw [values,dite_eq_left i.isLt]

theorem weight_value {x : Contact.Inputs} (n : OrdinaryNodes x) (i : Fin 6) :
    values n (18+i.val)=w n (pure6 i) := by
  rw [values,dite_eq_right (by omega)]
  have e : 18+i.val-18=i.val := by omega
  have l : 18+i.val-18<6 := by rw [e]; exact i.isLt
  rw [dite_eq_left l]
  congr 2
  exact Fin.ext e

theorem base_cov {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x) (k : ℕ) :
    RealInterval.Covers (baseBoxes k) (values n k) := by
  by_cases h : k<18
  · simp only [baseBoxes,values,dite_eq_left h,RealInterval.Covers]
    exact source_cov n d ⟨k,h⟩
  · simp [baseBoxes,h,RealInterval.Covers]

local notation "Rr" => E.r

def pureTerms : Fin 7→E :=
  ![0,Rr 0*Rr 5,Rr 0*Rr 6,Rr 0*Rr 7,Rr 0,Rr 0*Rr 1,1]

theorem pure_eval {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x) :
    real (values n) ∘ pureTerms=ts n∘pure7 := by
  rw [pure_alignment n d]
  ext i
  fin_cases i
  all_goals first | rfl | simp [pureTerms,OrdinaryNodes.pureClock]

theorem weight_eval {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x) (i : Fin 6) :
    real (values n) (weightTerm pureTerms ⟨i.val,i.isLt.trans (by decide : 6<7)⟩)=w n (pure6 i) := by
  rw [weightTerm_eval,pure_eval n d]
  symm
  exact place_on _ _ ⟨i.val,i.isLt.trans (by decide : 6<7)⟩

def fullBoxes (k : ℕ) : Option QB :=
  if h : k<18 then some (sourceBoxes ⟨k,h⟩)
  else if h : k-18<6 then
    enclosure baseBoxes (weightTerm pureTerms ⟨k-18,h.trans (by decide : 6<7)⟩)
  else none

theorem full_cov {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x) (k : ℕ) :
    RealInterval.Covers (fullBoxes k) (values n k) := by
  by_cases h : k<18
  · simp only [fullBoxes,values,dite_eq_left h,RealInterval.Covers]
    exact source_cov n d ⟨k,h⟩
  by_cases l : k-18<6
  · rw [fullBoxes,dite_eq_right h,dite_eq_left l,values,dite_eq_right h,dite_eq_left l]
    have z := sound (values n) baseBoxes (base_cov n d)
      (weightTerm pureTerms ⟨k-18,l.trans (by decide : 6<7)⟩)
    rw [weight_eval n d ⟨k-18,l⟩] at z
    exact z
  · simp [fullBoxes,h,l,RealInterval.Covers]

@[simp] theorem eval2 (v : ℕ→ℝ) : real v (2:E)=(2:ℝ) := by
  simpa using r_num v 2
@[simp] theorem eval3 (v : ℕ→ℝ) : real v (3:E)=(3:ℝ) := by
  simpa using r_num v 3
@[simp] theorem eval4 (v : ℕ→ℝ) : real v (4:E)=(4:ℝ) := by
  simpa using r_num v 4
@[simp] theorem eval5 (v : ℕ→ℝ) : real v (5:E)=(5:ℝ) := by
  simpa using r_num v 5
@[simp] theorem eval6 (v : ℕ→ℝ) : real v (6:E)=(6:ℝ) := by
  simpa using r_num v 6
@[simp] theorem eval10 (v : ℕ→ℝ) : real v (10:E)=(10:ℝ) := by
  simpa using r_num v 10
@[simp] theorem eval14 (v : ℕ→ℝ) : real v (14:E)=(14:ℝ) := by
  simpa using r_num v 14
@[simp] theorem eval42 (v : ℕ→ℝ) : real v (42:E)=(42:ℝ) := by
  simpa using r_num v 42
@[simp] theorem eval56 (v : ℕ→ℝ) : real v (56:E)=(56:ℝ) := by
  simpa using r_num v 56
@[simp] theorem eval84 (v : ℕ→ℝ) : real v (84:E)=(84:ℝ) := by
  simpa using r_num v 84

def legT : E := 1-Rr 0*Rr 1
def xiT : E := (6+Rr 8)/10
def upsT : E := (6-Rr 8)/10

def unknownTerms : Fin 6→E :=
  ![Rr 0*Rr 3,Rr 0*Rr 4,Rr 0*((-Rr 16)/Rr 17-Rr 3-Rr 4),1-legT*xiT,1-legT*upsT,1]

theorem unknown_eval {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x) :
    real (values n) ∘ unknownTerms=ts n∘unknown := by
  ext i
  fin_cases i
  · change _=x.z*x.r
    simp [unknownTerms,values,srcVal]
  · change _=x.z*Contact.secondRootClock x
    simp [unknownTerms,values,srcVal]
  · change _=x.z*Contact.thirdRootClock x
    simp [unknownTerms,values,srcVal,Contact.thirdRootClock]
  · change _=ts n 9
    have h : ts n 9=1-leg x*ξ := radau_clock x d ξ
    rw [h]
    simp [unknownTerms,values,srcVal,ξ,leg,stageA,legT,xiT]
  · change _=ts n 10
    have h : ts n 10=1-leg x*υ := radau_clock x d υ
    rw [h]
    simp [unknownTerms,values,srcVal,υ,leg,stageA,legT,upsT]
  · change _=ts n 12
    rw [origin_one n d]
    simp [unknownTerms]

def pTerm (u : E) : E := u^3+Rr 2*u^2+(Rr 2^2/(Rr 2+6))*u
def sTerm (u : E) : E := Rr 9+Rr 10*u+Rr 11*u^2+u^3
def pgTerm (u : E) : E := pTerm u+Rr 12*sTerm u

theorem pg_eval {x : Contact.Inputs} (n : OrdinaryNodes x) (u : E) :
    real (values n) (pgTerm u)=(polyIn0 x).eval (real (values n) u) := by
  rw [pg_at,←kappa_eq,P_at]
  simp only [S,Contact.cubic_eval,one_mul]
  simp [pgTerm,pTerm,sTerm,values,srcVal,OldOrdinary.numerator]

def δTerm (u : E) : E :=
  Rr 9*(u^2/2-u^3/3)+Rr 10*(u^3/3-u^4/4)+Rr 11*(u^4/4-u^5/5)+u^5/5-u^6/6
def j4Term (u : E) : E := 1-14*u+56*u^2-84*u^3+42*u^4
def ΓTerm (u : E) : E := Rr 14+Rr 15*u+Rr 16*u^2+Rr 17*u^3
def aTerm : E := (δTerm (Rr 1)-Rr 13*(Rr 1*j4Term (Rr 0*Rr 1)))/ΓTerm (Rr 1)

private theorem prim_eval (a u : ℝ) (k : ℕ) :
    (primitive (C a*X^k)).eval u=(((k+1:ℕ):ℝ)⁻¹*a)*u^(k+1) := by
  rw [C_mul_X_pow_eq_monomial,primitive_monomial,eval_monomial]

theorem δ_eval {x : Contact.Inputs} (n : OrdinaryNodes x) (u : E) :
    real (values n) (δTerm u)=(deltaSource x).eval (real (values n) u) := by
  have h : R x=C (Contact.v65 x)*X^1+C (Contact.v63 x)*X^2+
      C (Contact.v61 x)*X^3+C 1*X^4 := by
    unfold R S Contact.cubic
    ring
  have g : X*R x=C (Contact.v65 x)*X^2+C (Contact.v63 x)*X^3+
      C (Contact.v61 x)*X^4+C 1*X^5 := by rw [h]; ring
  rw [delta_at,g,h]
  simp only [map_add,eval_add,eval_sub,prim_eval]
  simp [δTerm,values,srcVal]
  ring

theorem a_eval {x : Contact.Inputs} (n : OrdinaryNodes x) : real (values n) aTerm=aMass x := by
  have j4 (u : ℝ) : (J4:ℝ[X]).eval u=1-14*u+56*u^2-84*u^3+42*u^4 := by
    simp [J4,coeff4,Fin.sum_univ_succ]; ring
  simp [aTerm,δ_eval,ΓTerm,j4Term,values,srcVal,aMass,Contact.epsilon,Contact.Gamma,Contact.cubic_eval,
    hclock_eval,j4]

def knownSites : Fin 5→E := ![pureTerms 1,pureTerms 2,pureTerms 3,pureTerms 4,pureTerms 5]
def knownTerms : Fin 5→E :=
  ![Rr 19*pgTerm (Rr 5),Rr 20*pgTerm (Rr 6),Rr 21*pgTerm (Rr 7),Rr 22*pgTerm 1,Rr 23*aTerm]
def knownSlots (i : Fin 5) : Stage := pure6 ⟨i.val+1,by have := i.isLt; omega⟩

theorem known_eval {x : Contact.Inputs} (n : OrdinaryNodes x) (i : Fin 5) :
    real (values n) (knownTerms i)=known n (knownSlots i) := by
  fin_cases i
  · change real (values n) (Rr 19*pgTerm (Rr 5))=known n 1
    rw [r_m,r_r,pg_eval,show values n 19=w n 1 from weight_value n 1]
    change w n 1*(polyIn0 x).eval (real (values n) (Rr 5))=w n 1*(polyIn0 x).eval n.j
    rw [r_r,show values n 5=n.j from basic_value n 5]
  · change real (values n) (Rr 20*pgTerm (Rr 6))=known n 2
    rw [r_m,r_r,pg_eval,show values n 20=w n 2 from weight_value n 2]
    change w n 2*(polyIn0 x).eval (real (values n) (Rr 6))=w n 2*(polyIn0 x).eval n.k
    rw [r_r,show values n 6=n.k from basic_value n 6]
  · change real (values n) (Rr 21*pgTerm (Rr 7))=known n 3
    rw [r_m,r_r,pg_eval,show values n 21=w n 3 from weight_value n 3]
    change w n 3*(polyIn0 x).eval (real (values n) (Rr 7))=w n 3*(polyIn0 x).eval n.l
    rw [r_r,show values n 7=n.l from basic_value n 7]
  · change real (values n) (Rr 22*pgTerm (1))=known n 4
    rw [r_m,r_r,pg_eval,show values n 22=w n 4 from weight_value n 4]
    change w n 4*(polyIn0 x).eval (real (values n) (1))=w n 4*(polyIn0 x).eval 1
    rw [r_one]
  · change real (values n) (Rr 23*aTerm)=known n 8
    rw [r_m,r_r,a_eval,show values n 23=w n 8 from weight_value n 5]
    rfl

theorem known_sites_eval {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x) (i : Fin 5) :
    real (values n) (knownSites i)=ts n (knownSlots i) := by
  have j := congrFun (pure_eval n d) (⟨i.val+1,by have := i.isLt; omega⟩:Fin 7)
  fin_cases i <;> exact j

def ghostTerm (i : Fin 6) : E :=
  -sumF (fun j => knownTerms j*cardTerm unknownTerms i (knownSites j))

def knownEmbedding : Fin 5↪Stage :=
  ⟨knownSlots,fun i j eq => Fin.ext (by
    have f := congrArg (fun k : Fin 6 => k.val) (pure6.injective eq)
    change i.val+1=j.val+1 at f
    omega)⟩

theorem knownSelected (j : Stage) :
    (j=8 ∨ (1 ≤ j.val ∧ j.val≤4)) → ∃ i, knownSlots i=j := by
  decide +kernel +revert

theorem ghost_eval {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x) (i : Fin 6) :
    real (values n) (ghostTerm i)=ghostExtra n i := by
  simp only [ghostTerm,r_n,sumF_eval,r_m,known_eval,cardTerm_eval,unknown_eval n d,known_sites_eval n d,ghostExtra,
    cardinalMass,LinearMap.neg_apply,quad_apply]
  congr 1
  let h := Lagrange.basis Finset.univ (ts n∘unknown) i
  let β : Stage→ℝ := fun j => known n j*h.eval (ts n j)
  change (∑ j : Fin 5, β (knownSlots j))=∑ j : Stage,β j
  calc
    _ = ∑ j ∈ Finset.univ.map knownEmbedding,β j := by rw [Finset.sum_map]; rfl
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ outside
      have out : ¬(j=8 ∨ (1 ≤ j.val ∧ j.val≤4)) := by
        intro g
        obtain ⟨i,hi⟩ := knownSelected j g
        exact outside (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
      have e : known n j=0 := by
        unfold known
        rw [ite_eq_right (fun z => out (Or.inl z)),ite_eq_right (fun z => out (Or.inr z))]
      change known n j*h.eval (ts n j)=0
      rw [e,zero_mul]

theorem verified_pure (i : Fin 6) :
    live (enclosure baseBoxes (weightTerm pureTerms ⟨i.val,i.isLt.trans (by decide : 6<7)⟩))=true := by
  decide +kernel +revert

theorem verified_ghost (i : Fin 5) :
    live (enclosure fullBoxes (ghostTerm ⟨i.val,i.isLt.trans (by decide : 5<6)⟩))=true := by
  decide +kernel +revert

theorem literal_mass_live {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x) :
    MassLive n := by
  constructor
  · intro i
    have h := nonzero (values n) baseBoxes (base_cov n d)
      (weightTerm pureTerms ⟨i.val,i.isLt.trans (by decide : 6<7)⟩) (verified_pure i)
    rw [weight_eval n d i] at h
    exact h
  · intro i
    have h := nonzero (values n) fullBoxes (full_cov n d)
      (ghostTerm ⟨i.val,i.isLt.trans (by decide : 5<6)⟩) (verified_ghost i)
    rw [ghost_eval n d,←mass_ghost n i] at h
    exact h

end RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.MassInterval

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.MassInterval.literal_mass_live
