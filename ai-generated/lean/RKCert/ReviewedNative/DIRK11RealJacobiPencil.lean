module

public import RKCert.ReviewedNative.DIRK11JacobiQuadrature
public import RKCert.ReviewedNative.DIRK11D360RealRoot
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-! A real split of the genuine ordinary Jacobi pencil by exact signs.
Unlike a spectral argument, this avoids computing any matrix eigenvalues. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open Polynomial Set
open scoped BigOperators
open scoped Polynomial

private theorem root_between (f : ℝ[X]) {a b : ℝ} (ab : a < b)
    (hs : f.eval a * f.eval b < 0) : ∃ x∈Ioo a b, f.eval x=0 := by
  have cont := f.continuous.continuousOn (s:=Icc a b)
  rcases mul_neg_iff.mp hs with ⟨pa,nb⟩ | ⟨na,pb⟩
  · obtain ⟨x,hx,he⟩ := intermediate_value_Icc' ab.le cont
      (show (0:ℝ)∈Icc (f.eval b) (f.eval a) from ⟨nb.le,pa.le⟩)
    refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,he⟩
    · intro e; rw [← e] at he; exact pa.ne' he
    · intro e; rw [e] at he; exact nb.ne he
  · obtain ⟨x,hx,he⟩ := intermediate_value_Icc ab.le cont
      (show (0:ℝ)∈Icc (f.eval a) (f.eval b) from ⟨na.le,pb.le⟩)
    refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,he⟩
    · intro e; rw [← e] at he; exact na.ne he
    · intro e; rw [e] at he; exact pb.ne' he

private theorem J4_eval_expanded (x : ℝ) :
    (J4 : ℝ[X]).eval x = 1-14*x+56*x^2-84*x^3+42*x^4 := by
  simp [J4,coeff4,Fin.sum_univ_succ]
  ring

private theorem J5_eval_expanded (x : ℝ) :
    (J5 : ℝ[X]).eval x = -1+20*x-120*x^2+300*x^3-330*x^4+132*x^5 := by
  simp [J5,coeff5,Fin.sum_univ_succ]
  ring

/-- Exact disjoint rational brackets for the four reference roots. -/
theorem J4_four_brackets : ∃ a b c d : ℝ,
    a∈Ioo (1/9:ℝ) (1/8) ∧ b∈Ioo (1/3:ℝ) (3/8) ∧
    c∈Ioo (5/8:ℝ) (2/3) ∧ d∈Ioo (7/8:ℝ) (8/9) ∧
    (J4 : ℝ[X]).eval a=0 ∧ J4.eval b=0 ∧ J4.eval c=0 ∧ J4.eval d=0 := by
  have fa : (J4 : ℝ[X]).eval (1/9:ℝ) * J4.eval (1/8:ℝ) < 0 := by
    simp only [J4_eval_expanded]; norm_num
  obtain ⟨a,ha,ea⟩ := root_between J4 (by norm_num) fa
  have fb : (J4 : ℝ[X]).eval (1/3:ℝ) * J4.eval (3/8:ℝ) < 0 := by
    simp only [J4_eval_expanded]; norm_num
  obtain ⟨b,hb,eb⟩ := root_between J4 (by norm_num) fb
  have fc : (J4 : ℝ[X]).eval (5/8:ℝ) * J4.eval (2/3:ℝ) < 0 := by
    simp only [J4_eval_expanded]; norm_num
  obtain ⟨c,hc,ec⟩ := root_between J4 (by norm_num) fc
  have fd : (J4 : ℝ[X]).eval (7/8:ℝ) * J4.eval (8/9:ℝ) < 0 := by
    simp only [J4_eval_expanded]; norm_num
  obtain ⟨d,hd,ed⟩ := root_between J4 (by norm_num) fd
  exact ⟨a,b,c,d,ha,hb,hc,hd,ea,eb,ec,ed⟩

/-- At any root of J4, J5 has a short exact expression in the product x(1-x). -/
theorem J5_at_J4_root {x : ℝ} (h : (J4 : ℝ[X]).eval x=0) :
    (J5 : ℝ[X]).eval x = -(2*x-1)*(4-28*(x*(1-x)))/7 := by
  rw [J4_eval_expanded] at h
  rw [J5_eval_expanded]
  have rem : (-1+20*x-120*x^2+300*x^3-330*x^4+132*x^5) -
      (-(2*x-1)*(4-28*(x*(1-x)))/7) =
      (2*x-1)*11/7*(1-14*x+56*x^2-84*x^3+42*x^4) := by ring
  rw [h,mul_zero,sub_eq_zero] at rem
  exact rem

/-- At the four ordered roots the signs of J5 are positive, negative,
positive, negative. Narrow brackets for the two inner roots avoid
using any numerical root approximations. -/
theorem alternating_reference : ∃ a b c d : ℝ, 0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<1 ∧
    (J4 : ℝ[X]).eval a=0 ∧ J4.eval b=0 ∧ J4.eval c=0 ∧ J4.eval d=0 ∧
    0<J5.eval a ∧ J5.eval b<0 ∧ 0<J5.eval c ∧ J5.eval d<0 := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ea,eb,ec,ed⟩ := J4_four_brackets
  have ba : 0 < 4-28*(a*(1-a)) := by
    have l := ha.1
    have u := ha.2
    nlinarith [sq_nonneg a]
  have bd : 0 < 4-28*(d*(1-d)) := by
    have l := hd.1
    have u := hd.2
    nlinarith [sq_nonneg (1-d)]
  have bb : 4-28*(b*(1-b)) < 0 := by
    have l : 1/3 < b := hb.1
    have u : b < 3/8 := hb.2
    nlinarith [mul_pos (show 0<b by linarith) (show 0<3/8-b by linarith)]
  have bc : 4-28*(c*(1-c)) < 0 := by
    have l : 5/8 < c := hc.1
    have u : c < 2/3 := hc.2
    nlinarith [mul_pos (show 0<1-c by linarith) (show 0<c-5/8 by linarith)]
  refine ⟨a,b,c,d,by linarith [ha.1],by linarith [ha.2,hb.1],by linarith [hb.2,hc.1],
    by linarith [hc.2,hd.1],by linarith [hd.2],ea,eb,ec,ed,?_,?_,?_,?_⟩
  · rw [J5_at_J4_root ea]; exact div_pos
      (mul_pos (by linarith [ha.2]) ba) (by norm_num)
  · rw [J5_at_J4_root eb]; exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by linarith [hb.2]) bb) (by norm_num)
  · rw [J5_at_J4_root ec]; exact div_pos
      (mul_pos_of_neg_of_neg (by linarith [hc.1]) bc) (by norm_num)
  · rw [J5_at_J4_root ed]; exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by linarith [hd.1]) bd) (by norm_num)


/-- The selected D360 interval stays inside 0<z<1 and fixes the live
Jacobi guards J4(z)>0 and -1<J5(z)/J4(z)<0. -/
theorem interval_guards {z : ℝ} (lo : 4/9<z) (hi : z<5/11) :
    0<z ∧ z<1 ∧ 0<(J4:ℝ[X]).eval z ∧
      -1<J5.eval z/J4.eval z ∧ J5.eval z/J4.eval z<0 := by
  let t := z-4/9
  have t0 : 0≤t := by dsimp [t]; linarith
  have t1 : t≤1/90 := by dsimp [t]; linarith
  have t2 : t^2≤(1/90)*t := by nlinarith [mul_nonneg t0 (sub_nonneg.mpr t1)]
  have t3 : t^3≤(1/90)*t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr t1)]
  have t4 : t^4≤(1/90)*t^3 := by nlinarith [mul_nonneg (pow_nonneg t0 3) (sub_nonneg.mpr t1)]
  have t5 : t^5≤(1/90)*t^4 := by nlinarith [mul_nonneg (pow_nonneg t0 4) (sub_nonneg.mpr t1)]
  have a : (J4 : ℝ[X]).eval z =
      227/2187+(182/243)*t-(56/9)*t^2-(28/3)*t^3+42*t^4 := by
    rw [J4_eval_expanded]; dsimp [t]; ring
  have b : (J4 : ℝ[X]).eval z+J5.eval z =
      776/19683+(3778/2187)*t-(352/243)*t^2-(952/27)*t^3+(16/3)*t^4+132*t^5 := by
    rw [J4_eval_expanded,J5_eval_expanded]; dsimp [t]; ring
  have c : -(J5 : ℝ[X]).eval z =
      1267/19683-(2140/2187)*t-(1160/243)*t^2+(700/27)*t^3+(110/3)*t^4-132*t^5 := by
    rw [J5_eval_expanded]; dsimp [t]; ring
  have P (k : ℕ) : 0≤t^k := pow_nonneg t0 _
  have az : 0<(J4:ℝ[X]).eval z := by
    rw [a]; linarith [P 4]
  have bz : 0<(J4:ℝ[X]).eval z+J5.eval z := by
    rw [b]; linarith [P 4,P 5]
  have cz : 0< -(J5:ℝ[X]).eval z := by
    rw [c]; linarith [P 3,P 4]
  refine ⟨by linarith,by linarith,az,?_,?_⟩
  · rw [lt_div_iff₀ az]; linarith
  · exact div_neg_of_neg_of_pos (by linarith) az

/-- The same exact real interval gives all five distinct interior
ordinary nodes, including the parameter z itself. Four other nodes
then remain for the old cubic and the fifth-pure branch a. -/
theorem pencil_five_interior {z : ℝ} (lo : 4/9<z) (hi : z<5/11) :
    ∃ u : Fin 5 → ℝ, Function.Injective u ∧ (∀ i, u i∈Ioo (0:ℝ) 1) ∧
      (∀ i, (pencil z).eval (u i)=0) := by
  obtain ⟨_,_,Jz,lμ,hμ⟩ := interval_guards lo hi
  obtain ⟨a,b,c,d,oa,ab,bc,cd,d1,ea,eb,ec,ed,sa,sb,sc,sd⟩ := alternating_reference
  -- The reference roots were placed in the unit interval in the bracket proof.
  have ord : 0<a ∧ d<1 := ⟨oa,d1⟩
  have atroot (v : ℝ) (pp : (J4:ℝ[X]).eval v=0) :
      (pencil z).eval v = (J4:ℝ[X]).eval z * J5.eval v := by
    simp [pencil,pp]
  have at0 : (pencil z).eval 0=-(J4.eval z+J5.eval z) := by
    simp [pencil,J4_eval_expanded,J5_eval_expanded]; ring
  have at1 : (pencil z).eval 1=J4.eval z-J5.eval z := by
    simp [pencil,J4_eval_expanded,J5_eval_expanded]; norm_num
  have sz : (J5 : ℝ[X]).eval z<0 := (div_lt_iff₀ Jz).mp hμ |>.trans_eq (zero_mul _)
  have s0 : (pencil z).eval 0 <0 := by
    rw [at0]; have := (lt_div_iff₀ Jz).mp lμ; linarith
  have s1 : 0<(pencil z).eval 1 := by rw [at1]; linarith
  have pa : 0<(pencil z).eval a := by rw [atroot a ea]; exact mul_pos Jz sa
  have pb : (pencil z).eval b<0 := by rw [atroot b eb]; exact mul_neg_of_pos_of_neg Jz sb
  have pc : 0<(pencil z).eval c := by rw [atroot c ec]; exact mul_pos Jz sc
  have pd : (pencil z).eval d<0 := by rw [atroot d ed]; exact mul_neg_of_pos_of_neg Jz sd
  obtain ⟨r0,h0,e0⟩ := root_between (pencil z) ord.1 (mul_neg_of_neg_of_pos s0 pa)
  obtain ⟨r1,h1,e1⟩ := root_between (pencil z) ab (mul_neg_of_pos_of_neg pa pb)
  obtain ⟨r2,h2,e2⟩ := root_between (pencil z) bc (mul_neg_of_neg_of_pos pb pc)
  obtain ⟨r3,h3,e3⟩ := root_between (pencil z) cd (mul_neg_of_pos_of_neg pc pd)
  obtain ⟨r4,h4,e4⟩ := root_between (pencil z) ord.2 (mul_neg_of_neg_of_pos pd s1)
  let u : Fin 5 → ℝ := ![r0,r1,r2,r3,r4]
  refine ⟨u,?_,?_,?_⟩
  · intro i j same
    fin_cases i <;> fin_cases j <;> simp [u] at same ⊢ <;>
      linarith [h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1]
  · intro i
    fin_cases i <;> simp [u,Set.mem_Ioo] <;>
      constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]
  · intro i
    fin_cases i <;> simp [u,e0,e1,e2,e3,e4]


private theorem pencil_degree_le (z : ℝ) : (pencil z).natDegree≤5 := by
  have j4 : (J4 : ℝ[X]).natDegree≤4 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow (R:=ℝ) (n:=(i:ℕ)) |>.trans_le (by have := i.isLt; omega))
  have j5 : (J5 : ℝ[X]).natDegree≤5 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow (R:=ℝ) (n:=(i:ℕ)) |>.trans_le (by have := i.isLt; omega))
  exact natDegree_sub_le_of_le ((natDegree_C_mul_le _ _).trans j5)
    ((natDegree_C_mul_le _ _).trans (j4.trans (by decide : 4≤5)))

/-- Every selected real D360 root has fully split ordinary clocks and
live endpoint gaps. The returned seven chronological labels need not
follow numerical order; the exact cofactor for a selects an interior
node subsequently. -/
theorem real_pure_clock_entrance :
    ∃ z : ℝ, z∈Ioo ((4:ℝ)/9) (5/11) ∧ D360.realD.eval z=0 ∧
      ∃ t : Fin 7 → ℝ, Function.Injective t ∧ t 0=0 ∧ t 6=1 ∧
        (∀ i : Fin 5, (pencil z).eval (t i.succ.castSucc)=0) ∧
        (∀ i : Fin 5, t i.succ.castSucc∈Ioo (0:ℝ) 1) ∧
        ∃ j : Fin 5, t j.succ.castSucc=z := by
  obtain ⟨z,zI,zroot⟩ := D360.exists_real_clock
  change z∈Ioo ((4:ℝ)/9) (5/11) at zI
  obtain ⟨u,distinct,ui,uP⟩ := pencil_five_interior zI.1 zI.2
  let t : Fin 7 → ℝ := Fin.cons (α:=fun _=>ℝ) 0 (Fin.snoc u 1)
  have include_u (i : Fin 5) : t i.succ.castSucc=u i := by
    have h : i.succ.castSucc=i.castSucc.succ := by apply Fin.ext; rfl
    simp [t,h]
  have endpoints : t 0=0 ∧ t 6=1 := by
    constructor
    · simp [t]
    · change Fin.cons (α:=fun _=>ℝ) 0 (Fin.snoc u 1) (Fin.last 5).succ=1
      rw [Fin.cons_succ,Fin.snoc_last]
  have inc : Function.Injective t := by
    have part : Function.Injective (Fin.snoc u 1) := by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro j
        refine Fin.lastCases (by simp) (fun j h => ?_) j
        have eq : (1:ℝ)=u j := by simpa only [Fin.snoc_last,Fin.snoc_castSucc] using h
        exact ((ui j).2.ne eq.symm).elim
      · intro j
        refine Fin.lastCases (fun h => ?_) (fun j h => ?_) j
        · have eq : u i=(1:ℝ) := by simpa only [Fin.snoc_last,Fin.snoc_castSucc] using h
          exact ((ui i).2.ne eq).elim
        · exact congrArg Fin.castSucc (distinct (by simpa using h))
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases (by simp) (fun j h => ?_) j
      refine Fin.lastCases ?_ (fun j => ?_) j h
      · intro e
        exact (zero_ne_one (by simpa only [t,Fin.cons_zero,Fin.cons_succ,Fin.snoc_last] using e : (0:ℝ)=1)).elim
      · intro e
        have eq : (0:ℝ)=u j := by simpa [t] using e
        exact ((ui j).1.ne eq).elim
    · intro j
      refine Fin.cases (fun h => ?_) (fun j h => ?_) j
      · refine Fin.lastCases ?_ (fun i => ?_) i h
        · intro e
          exact (one_ne_zero (by simpa only [t,Fin.cons_zero,Fin.cons_succ,Fin.snoc_last] using e : (1:ℝ)=0)).elim
        · intro e
          have eq : u i=(0:ℝ) := by simpa [t] using e
          exact ((ui i).1.ne eq.symm).elim
      · exact congrArg Fin.succ (part (by simpa [t] using h))
  have pencil0 : (pencil z).eval z=0 := by
    simp only [pencil,eval_sub,eval_mul,eval_C]
    ring
  have jz : ∃ j, u j=z := by
    classical
    let U := Finset.univ.image u
    have sz : U.card=5 := by
      rw [Finset.card_image_of_injective _ distinct,Finset.card_univ,Fintype.card_fin]
    have cen : ∀ x ∈ U, (pencil z).eval x=0 := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact uP i
    have ne : pencil z≠0 := by
      intro zero
      obtain ⟨_,_,j4pos,_,ratio⟩ := interval_guards zI.1 zI.2
      have j5neg : (J5:ℝ[X]).eval z<0 :=
        ((div_lt_iff₀ j4pos).mp ratio).trans_eq (zero_mul _)
      have v : (pencil z).eval 1=0 := by rw [zero,eval_zero]
      simp only [pencil,eval_sub,eval_mul,eval_C,J4_eval_expanded,J5_eval_expanded] at v
      norm_num at v
      linarith [show (J4:ℝ[X]).eval z=1-14*z+56*z^2-84*z^3+42*z^4 from J4_eval_expanded z,
        show (J5:ℝ[X]).eval z=-1+20*z-120*z^2+300*z^3-330*z^4+132*z^5 from J5_eval_expanded z]
    have roots := roots_eq_of_natDegree_le_card_of_ne_zero cen (by rw [sz]; exact pencil_degree_le z) ne
    have hzmem := (mem_roots ne).mpr pencil0
    rw [roots] at hzmem
    exact (Finset.mem_image.mp (Finset.mem_def.mpr hzmem)).imp (fun _ h => h.2)
  obtain ⟨j,hj⟩ := jz
  refine ⟨z,zI,zroot,t,inc,endpoints.1,endpoints.2,?_,?_,j,?_⟩
  · intro i; rw [include_u]; exact uP i
  · intro i; rw [include_u]; exact ui i
  · rw [include_u,hj]


set_option maxHeartbeats 1000000 in
/-- No algebraic coefficient side-condition remains for the seven
pure weighted nodes: the actual monic nodal polynomial has the
required exact Jacobi-pencil normalization. -/
theorem real_pure_nodal
    {z : ℝ} (lo : 4/9<z) (hi : z<5/11) (t : Fin 7 → ℝ)
    (inj : Function.Injective t) (zero : t 0=0) (one : t 6=1)
    (roots : ∀ i : Fin 5, (pencil z).eval (t i.succ.castSucc)=0) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree=7 ∧
      (∀ j, P.eval (t j)=0) ∧ ∃ s : ℝ, P=C s*weight*pencil z := by
  classical
  let B : ℝ[X] := weight*pencil z
  let Q := Lagrange.nodal Finset.univ t
  have deg : B.natDegree≤7 := by
    have w : (weight : ℝ[X]).natDegree≤2 := by
      unfold weight
      apply natDegree_mul_le.trans
      have h : (1-X : ℝ[X]).natDegree≤1 := (natDegree_sub_le 1 X).trans (by simp)
      simp only [natDegree_X]
      exact Nat.add_le_add_left h _
    exact natDegree_mul_le.trans (Nat.add_le_add w (pencil_degree_le z))
  have h0 : B ≠ 0 := by
    have wp : (weight : ℝ[X]).eval (1/2)=1/4 := by norm_num [weight]
    have wn : (weight : ℝ[X])≠0 := by
      intro h; rw [h,eval_zero] at wp; norm_num at wp
    have pn : (pencil z)≠0 := by
      obtain ⟨_,_,j4pos,_,ratio⟩ := interval_guards lo hi
      have j5neg : (J5:ℝ[X]).eval z<0 :=
        ((div_lt_iff₀ j4pos).mp ratio).trans_eq (zero_mul _)
      intro bad
      have m : (pencil z).eval 1 = (J4:ℝ[X]).eval z-J5.eval z := by
        simp [pencil,J4_eval_expanded,J5_eval_expanded]; norm_num
      rw [bad,eval_zero] at m
      linarith
    exact mul_ne_zero wn pn
  have alld (j : Fin 7) : B.eval (t j)=0 := by
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [zero]; simp [B,weight]
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · have hh : (Fin.last 5).succ=(6:Fin 7) := rfl
        rw [hh,one]; simp [B,weight]
      · have hh : i.castSucc.succ=i.succ.castSucc := by apply Fin.ext; rfl
        rw [hh]; change (weight*pencil z).eval (t i.succ.castSucc)=0
        rw [eval_mul,roots i,mul_zero]
  let U := Finset.univ.image t
  have ucard : U.card=7 := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have atU : ∀ x∈U, B.eval x=0 := by
    intro x hx; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact alld j
  have rootsB := roots_eq_of_natDegree_le_card_of_ne_zero atU (by rwa [ucard]) h0
  have nB : B.natDegree=7 := by
    refine le_antisymm deg ?_
    have c := card_roots' B
    rw [rootsB] at c
    change U.card≤B.natDegree at c
    rwa [ucard] at c
  have eq := C_leadingCoeff_mul_prod_multiset_X_sub_C (p:=B) (by
    rw [rootsB,nB]
    exact ucard)
  have prodEq : (B.roots.map fun a => X-C a).prod=Q := by
    rw [rootsB]
    change (∏ a∈U, (X-C a)) = _
    change _ = Lagrange.nodal Finset.univ t
    rw [Lagrange.nodal_eq]
    exact Finset.prod_image (fun i _ j _ e => inj e)
  have eq' : B=C B.leadingCoeff*Q := eq.symm.trans (congrArg (fun u => C B.leadingCoeff*u) prodEq)
  refine ⟨Q,Lagrange.nodal_monic,by simp [Q,Lagrange.natDegree_nodal],
    fun j => Lagrange.eval_nodal_at_node (Finset.mem_univ j),B.leadingCoeff⁻¹,?_⟩
  have nz : B.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr h0
  change Q=C B.leadingCoeff⁻¹*weight*pencil z
  calc
    _ = C B.leadingCoeff⁻¹*(C B.leadingCoeff*Q) := by
      rw [←mul_assoc,←C_mul,inv_mul_cancel₀ nz,C_1,one_mul]
    _ = C B.leadingCoeff⁻¹*B := congrArg (fun c => C B.leadingCoeff⁻¹*c) eq'.symm
    _ = _ := mul_assoc _ _ _ |>.symm

/-- An actual real degree-ten seven-node quadrature from the actual
degree-360 polynomial. No matrix or order-eleven tableau is claimed here. -/
theorem exists_real_d360_quadrature :
    ∃ z : ℝ, z∈Ioo ((4:ℝ)/9) (5/11) ∧ D360.realD.eval z=0 ∧
      ∃ t : Fin 7 → ℝ, Function.Injective t ∧ t 0=0 ∧ t 6=1 ∧
        (∃ j : Fin 5, t j.succ.castSucc=z) ∧
        ∀ q : ℝ[X], q.natDegree≤10 →
          quad (seven_weights t) t q=integral01 q := by
  obtain ⟨z,hz,root,t,inj,h0,h1,hs,_,i,hi⟩ := real_pure_clock_entrance
  obtain ⟨P,pm,pd,zeros,s,hp⟩ := real_pure_nodal hz.1 hz.2 t inj h0 h1 hs
  refine ⟨z,hz,root,t,inj,h0,h1,⟨i,hi⟩,?_⟩
  apply eleven_quadratures _ _ z s P pm pd hp (fun j => Or.inr (zeros j))
  intro k hk
  exact seven_weights_spec t inj ⟨k,hk⟩

end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.exists_real_d360_quadrature
