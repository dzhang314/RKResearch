module

public import NativeCloneClocks
public import PhysicalEndpoint
public import SquarePolynomialSemantic

@[expose] public section

namespace ERKPhysical.NativeScalar
open Cards ClockMesh FinalQuadratic Polynomial Finset
open scoped Matrix
set_option maxRecDepth 140000
set_option maxHeartbeats 0

noncomputable def clock : Fin 17→ℝ := A *ᵥ 1

theorem c0 : clock 0=v 1304 := by rw [clock,literalInitialClock]; exact zero_V.symm
theorem c6 : clock 6=v 8 := by
  rw [clock,literalSeventhClock]; simpa only [Int.cast_one, Nat.cast_ofNat] using ((literal_rep 1 3) 8 (by decide +kernel)).symm
theorem c7 : clock 7=v 0 := literalHighClock 0
theorem c8 : clock 8=v 1 := literalHighClock 1
theorem c9 : clock 9=v 2 := literalHighClock 2
theorem c10 : clock 10=v 9 := literalHighClock 3
theorem c11 : clock 11=v 5 := literalHighClock 4
theorem c12 : clock 12=v 3 := repeatedU
theorem c13 : clock 13=v 3 := repeatedV
theorem c14 : clock 14=v 125 := nativeX
theorem c15 : clock 15=v 7 := nativeY
theorem c16 : clock 16=v 10 := by rw [clock,terminal_clock]; exact_mod_cast (literal_V (i:=10) 1 (by decide +kernel) (by decide +kernel)).symm

private theorem sum10_open (f : Nat→ℝ) : (∑ i∈range 10,f i)=0+f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9 := by
  rw [sum_range_succ f 9,
    sum_range_succ f 8,
    sum_range_succ f 7,
    sum_range_succ f 6,
    sum_range_succ f 5,
    sum_range_succ f 4,
    sum_range_succ f 3,
    sum_range_succ f 2,
    sum_range_succ f 1,
    sum_range_succ f 0,sum_range_zero]

private theorem sum17_open (f : Nat→ℝ) : (∑ i∈range 17,f i)=0+f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16 := by
  rw [sum_range_succ f 16,
    sum_range_succ f 15,
    sum_range_succ f 14,
    sum_range_succ f 13,
    sum_range_succ f 12,
    sum_range_succ f 11,
    sum_range_succ f 10,
    sum_range_succ f 9,
    sum_range_succ f 8,
    sum_range_succ f 7,
    sum_range_succ f 6,
    sum_range_succ f 5,
    sum_range_succ f 4,
    sum_range_succ f 3,
    sum_range_succ f 2,
    sum_range_succ f 1,
    sum_range_succ f 0,sum_range_zero]


private theorem split_readout : v 4938+v 4939=v 4902 := by
  rw [add_sound split_ops.1,add_sound split_ops.2.1,neg_sound split_ops.2.2.1,
    mul_sound split_ops.2.2.2.1,literal_rep 1 2 125 split_ops.2.2.2.2]
  norm_num
  ring

theorem rough_b_address : ∀ j:Fin 17,0<j.val→j.val<6→idsB[j.val]! =zeroId :=
  by decide +kernel
theorem rough_b_zero (j : Fin 17) (hp : 0<j.val) (hl : j.val<6) : b j=0 := by
  change v (idsB[j.val]!)=0
  rw [rough_b_address j hp hl,zero_V]

private theorem folded_shift (f : ℝ→ℝ) :
    ∑ i : Fin 17,p i*f (clock i)=
    v 4783*f (v 1304)+v 4800*f (v 8)+v 4817*f (v 0)+v 4834*f (v 1)+
    v 4851*f (v 2)+v 4868*f (v 9)+v 4885*f (v 5)+
    (v 4938+v 4939)*f (v 3)+v 4919*f (v 125)+v 4936*f (v 7) := by
  let u (j : Nat) := v (pids[j]!)*f (clock (atStage j))
  have first : (∑ i : Fin 17,p i*f (clock i))=(∑ i : Fin 17,u i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    have e : atStage i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [show u i.val=v (pids[i.val]!)*f (clock (atStage i.val)) from rfl,e]
    rfl
  rw [first,Fin.sum_univ_eq_sum_range u 17,sum17_open]
  simp only [u,show atStage 0=(0:Fin 17) by decide,
    show atStage 1=(1:Fin 17) by decide,
    show atStage 2=(2:Fin 17) by decide,
    show atStage 3=(3:Fin 17) by decide,
    show atStage 4=(4:Fin 17) by decide,
    show atStage 5=(5:Fin 17) by decide,
    show atStage 6=(6:Fin 17) by decide,
    show atStage 7=(7:Fin 17) by decide,
    show atStage 8=(8:Fin 17) by decide,
    show atStage 9=(9:Fin 17) by decide,
    show atStage 10=(10:Fin 17) by decide,
    show atStage 11=(11:Fin 17) by decide,
    show atStage 12=(12:Fin 17) by decide,
    show atStage 13=(13:Fin 17) by decide,
    show atStage 14=(14:Fin 17) by decide,
    show atStage 15=(15:Fin 17) by decide,
    show atStage 16=(16:Fin 17) by decide,
    show pids[0]! = 4783 by decide +kernel,
    show pids[1]! = 1304 by decide +kernel,
    show pids[2]! = 1304 by decide +kernel,
    show pids[3]! = 1304 by decide +kernel,
    show pids[4]! = 1304 by decide +kernel,
    show pids[5]! = 1304 by decide +kernel,
    show pids[6]! = 4800 by decide +kernel,
    show pids[7]! = 4817 by decide +kernel,
    show pids[8]! = 4834 by decide +kernel,
    show pids[9]! = 4851 by decide +kernel,
    show pids[10]! = 4868 by decide +kernel,
    show pids[11]! = 4885 by decide +kernel,
    show pids[12]! = 4938 by decide +kernel,
    show pids[13]! = 4939 by decide +kernel,
    show pids[14]! = 4919 by decide +kernel,
    show pids[15]! = 4936 by decide +kernel,
    show pids[16]! = 1304 by decide +kernel,
    c0,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,show v 1304=0 from zero_V,zero_mul,zero_add,add_zero]
  ring

private theorem folded_pool (f : ℝ→ℝ) :
   ∑ i : Fin 10,w i*f (node i)=
    v 4783*f (v 1304)+v 4800*f (v 8)+v 4817*f (v 0)+v 4834*f (v 1)+
    v 4851*f (v 2)+v 4868*f (v 9)+v 4885*f (v 5)+
    v 4902*f (v 3)+v 4919*f (v 125)+v 4936*f (v 7) := by
  let u (i : Nat) := v (wIds[i]!)*f (v (nodeIds[i]!))
  change (∑ i : Fin 10,u i.val)=_
  rw [Fin.sum_univ_eq_sum_range u 10,sum10_open]
  simp only [u,show wIds[0]! = 4783 by decide +kernel,
    show wIds[1]! = 4800 by decide +kernel,
    show wIds[2]! = 4817 by decide +kernel,
    show wIds[3]! = 4834 by decide +kernel,
    show wIds[4]! = 4851 by decide +kernel,
    show wIds[5]! = 4868 by decide +kernel,
    show wIds[6]! = 4885 by decide +kernel,
    show wIds[7]! = 4902 by decide +kernel,
    show wIds[8]! = 4919 by decide +kernel,
    show wIds[9]! = 4936 by decide +kernel,
    show nodeIds[0]! = 1304 by decide +kernel,
    show nodeIds[1]! = 8 by decide +kernel,
    show nodeIds[2]! = 0 by decide +kernel,
    show nodeIds[3]! = 1 by decide +kernel,
    show nodeIds[4]! = 2 by decide +kernel,
    show nodeIds[5]! = 9 by decide +kernel,
    show nodeIds[6]! = 5 by decide +kernel,
    show nodeIds[7]! = 3 by decide +kernel,
    show nodeIds[8]! = 125 by decide +kernel,
    show nodeIds[9]! = 7 by decide +kernel,zero_add]

/-- Existing cardinal weights of the scalar rule are now paid on the
actual physical clocks, including the two genuine clones and split u. -/
theorem shiftOnActual (f : ℝ→ℝ) :
    (∑ i : Fin 17,p i*f (clock i))=∑ j : Fin 10,w j*f (node j) := by
  rw [folded_shift,folded_pool,split_readout]

theorem actualPolynomialShift (P : ℝ[X]) (hP : P.degree<10) :
    ∑ i : Fin 17,p i*P.eval (clock i)=mu 10 P := by
  rw [shiftOnActual (fun x=>P.eval x)]
  exact polynomial_payout P hP

theorem actualShiftMoment (n : Nat) (hn : n<10) :
    ∑ i : Fin 17,p i*(clock i)^n=simpleMoment arReal n := by
  have h : (X^n:ℝ[X]).degree<10 := by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hn
  have payout := actualPolynomialShift (X^n) h
  simp only [Polynomial.eval_pow,eval_X] at payout
  rw [payout,mu_apply,Finset.sum_eq_single n]
  · simp [Polynomial.coeff_X_pow]
  · intro j _ hj
    simp [Polynomial.coeff_X_pow,hj,Ne.symm hj]
  · intro hn'
    exact False.elim (hn' (mem_range.mpr hn))

theorem actualOrdinaryMoment (n : Nat) (hn : n≤10) :
    ∑ i : Fin 17,b i*(clock i)^n=arReal.lit 1 (n+1) := by
  induction n with
  | zero =>
    simpa [arReal,dotProduct] using weight_normalized
  | succ n ih =>
    have incl : n≤10 := by omega
    have hrec :
        (∑ i : Fin 17,b i*(clock i)^(n+1))=
        (∑ i : Fin 17,b i*(clock i)^n)-∑ i : Fin 17,p i*(clock i)^n := by
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [←full_complement i,pow_succ]
      change b i*(clock i^n*clock i)=b i*clock i^n-b i*(1-clock i)*clock i^n
      ring
    rw [hrec,ih incl,actualShiftMoment n (by omega)]
    have d1 : (n:ℝ)+1≠0 := by positivity
    have d2 : (n:ℝ)+2≠0 := by positivity
    simp only [simpleMoment,arReal,Nat.cast_add,Nat.cast_mul,Nat.cast_succ,Nat.cast_one]
    field_simp [d1,d2] <;> ring

theorem actualOrdinaryPolynomial (P : ℝ[X]) (n : Nat) (hn : n≤11) (hP : P.natDegree<n) :
    ∑ i : Fin 17,b i*P.eval (clock i)=nu n P := by
  simp_rw [Polynomial.eval_eq_sum_range' hP,Finset.mul_sum]
  rw [Finset.sum_comm,nu_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤10 := by have := mem_range.mp hj;omega
  rw [←actualOrdinaryMoment j hj',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms shiftOnActual
#print axioms actualShiftMoment
#print axioms actualOrdinaryMoment
#print axioms actualOrdinaryPolynomial
end ERKPhysical.NativeScalar
