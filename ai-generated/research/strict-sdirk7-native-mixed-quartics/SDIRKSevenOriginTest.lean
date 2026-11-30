module

public import SDIRKSevenLiteralAnchorPolys
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Original-row origin test, without grouping or clock distinctness -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Polynomial
open RKResearch.Certified.SDIRKSeven.Anchored
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

/-- Four actual fixed mask positions. The center c is not built into the
polynomial; its contribution is retained by the general origin identity. -/
def originMask (a : K) (r : Fin 3→K) : K[X] :=
  (X-C a)*(X-C (r 0))*(X-C (r 1))*(X-C (r 2))

def originDefect (z a : K) (r : Fin 3→K) : K :=
  uniformMean z (originMask a r)-
    uniformMean z ((X-C 3)*(X-C 1)*originMask a r)

def literalHeadPair (u : K) : K[X] :=
  (X-C (1+u))*(X-C (3-u))

/-- Fixed-arity polynomial extension of the paid power rows. The abstract
degree bound is chosen separately for the ordinary and seed tests. -/
theorem paid_fin8_polynomial {d : Nat} (x b : Fin 8→K) (M : K[X] →ₗ[K] K)
    (paid : ∀ j : Nat,j<d→(∑ i:Fin 8,b i*(x i)^j)=M (X^j))
    (F : K[X]) (hF : F.degree<(d:WithBot Nat)) :
    (∑ i:Fin 8,b i*F.eval (x i))=M F := by
  by_cases hz : F=0
  · simp [hz]
  have nd := (natDegree_lt_iff_degree_lt hz).mpr hF
  let row : K[X] →ₗ[K] K := ∑ i:Fin 8, b i • leval (x i)
  have row_apply (P : K[X]) : row P=∑ i:Fin 8,b i*P.eval (x i) := by
    simp [row,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,leval]
  rw [←row_apply F,as_sum_range_C_mul_X_pow' F nd,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [C_mul',map_smul,map_smul,row_apply]
  simp only [eval_pow,eval_X]
  rw [paid _ (Finset.mem_range.mp hj)]

/-- Reconstruct the physical eight slots; in particular the two center
positions are not discarded even if their clocks coincide with others. -/
theorem anchorChart_of_slot_reads {x : Fin 8→K} (u a c : K) (r : Fin 3→K)
    (x0 : x 0=1) (x1 : x 1=1+u) (x2 : x 2=3-u) (x3 : x 3=a) (x4 : x 4=c)
    (xr : ∀ i:Fin 3,x (i.succ.natAdd 4)=r i) :
    x=anchorChart u a c r := by
  funext i
  refine Fin.addCases (m:=4) (n:=4) ?_ ?_ i
  · intro j
    rw [anchorChart,Fin.append_left]
    fin_cases j
    exacts [x0,x1,x2,x3]
  · intro j
    rw [anchorChart_fixed]
    exact Fin.cases x4 xr j

private theorem maskDegree (a : K) (r : Fin 3→K) :
    (originMask a r).natDegree≤4 :=
  natDegree_mul_le_of_le
    (natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (natDegree_X_sub_C_le a) (natDegree_X_sub_C_le (r 0)))
      (natDegree_X_sub_C_le (r 1)))
    (natDegree_X_sub_C_le (r 2))

private theorem pairDegree (u : K) : (literalHeadPair u).natDegree≤2 :=
  natDegree_mul_le_of_le (natDegree_X_sub_C_le _) (natDegree_X_sub_C_le _)

@[simp] theorem originMask_at_a (a : K) (r : Fin 3→K) :
    (originMask a r).eval a=0 := by simp [originMask]

@[simp] theorem originMask_at_rear (a : K) (r : Fin 3→K) (i : Fin 3) :
    (originMask a r).eval (r i)=0 := by fin_cases i <;> simp [originMask]

private theorem pair_at_one (u : K) :
    (literalHeadPair u).eval 1=anchorPairOffset u-1 := by
  simp only [literalHeadPair,eval_mul,eval_sub,eval_C,eval_X,anchorPairOffset]
  ring

private theorem pair_eval (u t : K) :
    (literalHeadPair u).eval t=anchorPairOffset u+anchorPoly t := by
  simp only [literalHeadPair,eval_mul,eval_sub,eval_C,eval_X,anchorPairOffset,anchorPoly]
  ring

private theorem pair_split (u : K) :
    literalHeadPair u = (X-C 3)*(X-C 1)+C (anchorPairOffset u-1) := by
  unfold literalHeadPair anchorPairOffset
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat]
  ring

private theorem chart_at_a (u a c : K) (r : Fin 3→K) :
    anchorChart u a c r 3=a := by
  change Fin.append (![1,1+u,3-u,a] : Fin 4→K) (anchorFour c r) ((3:Fin 4).castAdd 4)=_
  rw [Fin.append_left]; rfl

private theorem chart_at_c (u a c : K) (r : Fin 3→K) :
    anchorChart u a c r 4=c := by
  change anchorChart u a c r ((0:Fin 4).natAdd 4)=_
  rw [anchorChart_fixed]; rfl

private theorem chart_at_rear (u a c : K) (r : Fin 3→K) (i : Fin 3) :
    anchorChart u a c r (i.succ.natAdd 4)=r i := by
  rw [anchorChart_fixed]; rfl

set_option maxHeartbeats 2700000 in
/-- Exactly one literal correction is left if the center is not masked.
Both payments use the original eight rows, including signed or zero
weights and every coincident clock. -/
theorem literal_origin_correction (z u a c : K) (r : Fin 3→K)
    (x b g : Fin 8→K) (hx : x=anchorChart u a c r)
    (mass : ∀ j:Nat,j<7→(∑ i:Fin 8,b i*(x i)^j)=uniformMean z (X^j))
    (seed : ∀ j:Nat,j<5→(∑ i:Fin 8,(b i*g i)*(x i)^j)=0)
    (g0 : g 0=1) (g1 : g 1=anchorPairOffset u) (g2 : g 2=anchorPairOffset u) :
    originDefect z a r+b 4*((originMask a r).eval c*(g 4+anchorPoly c))=0 := by
  subst x
  let x := anchorChart u a c r
  let κ := anchorPairOffset u
  let f := originMask a r
  let p := literalHeadPair u
  let δ := b 4*(f.eval c*(g 4+anchorPoly c))
  have f4 : f.natDegree≤4 := maskDegree a r
  have pf6 : (p*f).natDegree≤6 := natDegree_mul_le_of_le (pairDegree u) f4
  have f5 : f.degree<(5:WithBot Nat) :=
    lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (show f.natDegree<5 by omega))
  have pf7 : (p*f).degree<(7:WithBot Nat) :=
    lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (show (p*f).natDegree<7 by omega))
  have ff : f.degree<(7:WithBot Nat) := f5.trans (by decide)
  have raw := paid_fin8_polynomial (d:=5) x (fun i=>b i*g i) 0 (by simpa only [LinearMap.zero_apply] using seed)
    f f5
  have base := paid_fin8_polynomial (d:=7) x b (uniformMean z) mass f ff
  have paid := paid_fin8_polynomial (d:=7) x b (uniformMean z) mass (p*f) pf7
  let row (i : Fin 8) : Prop :=
    (b i*g i)*f.eval (x i) =
    κ*(b i*f.eval (x i)) - b i*((p*f).eval (x i)) + (if i=4 then δ else 0)
  have t0 : row 0 := by
    dsimp only [row]
    rw [g0,show x 0=1 from anchorChart_head₀ u a c r,eval_mul,
      show p.eval 1=κ-1 from pair_at_one u,ite_eq_right (by decide)]
    ring
  have t1 : row 1 := by
    dsimp only [row]
    rw [g1,show x 1=1+u from anchorChart_head₁ u a c r,eval_mul,ite_eq_right (by decide)]
    have h : p.eval (1+u)=0 := by simp [p,literalHeadPair]
    rw [h]
    change _ = anchorPairOffset u*(b 1*f.eval (1+u)) - b 1*(0*f.eval (1+u))+0
    ring
  have t2 : row 2 := by
    dsimp only [row]
    rw [g2,show x 2=3-u from anchorChart_head₂ u a c r,eval_mul,ite_eq_right (by decide)]
    have h : p.eval (3-u)=0 := by simp [p,literalHeadPair]
    rw [h]
    change _ = anchorPairOffset u*(b 2*f.eval (3-u)) - b 2*(0*f.eval (3-u))+0
    ring
  have tz (i : Fin 8) (hi : i≠4) (zero : f.eval (x i)=0) : row i := by
    simp only [row,eval_mul,zero,mul_zero,sub_zero,ite_eq_right hi,add_zero]
  have t3 : row 3 := tz 3 (by decide) (by
    rw [show x 3=a from chart_at_a u a c r]
    exact originMask_at_a a r)
  have t4 : row 4 := by
    dsimp only [row]
    rw [show x 4=c from chart_at_c u a c r,eval_mul,
      show p.eval c=κ+anchorPoly c from pair_eval u c,ite_eq_left rfl]
    dsimp only [δ]
    ring
  have tr (i : Fin 3) : row (i.succ.natAdd 4) := by
    apply tz
    · intro bad
      have va := congrArg Fin.val bad
      simp only [Fin.val_natAdd,Fin.val_succ] at va
      change 4+(i.val+1)=4 at va
      omega
    · rw [show x (i.succ.natAdd 4)=r i from chart_at_rear u a c r i]
      exact originMask_at_rear a r i
  have term (i : Fin 8) : row i := by
    fin_cases i
    exacts [t0,t1,t2,t3,t4,tr 0,tr 1,tr 2]
  have sum := Finset.sum_congr rfl (fun i (_ : i∈(Finset.univ:Finset (Fin 8)))=>term i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at sum
  simp only [LinearMap.zero_apply] at raw
  rw [raw,base,paid] at sum
  have sp : p*f=(X-C 3)*(X-C 1)*f+C (κ-1)*f := by
    change literalHeadPair u*f=_
    rw [pair_split,add_mul]
  rw [sp,map_add,C_mul',map_smul,smul_eq_mul] at sum
  change uniformMean z f-uniformMean z ((X-C 3)*(X-C 1)*f)+δ=0
  linear_combination -sum

/-- When the actual center is one of the four fixed mask labels, both
payments jointly kill the origin slope, with no interpolation premise. -/
theorem literal_origin_of_masked_center (z u a c : K) (r : Fin 3→K)
    (x b g : Fin 8→K) (hx : x=anchorChart u a c r)
    (mass : ∀ j:Nat,j<7→(∑ i:Fin 8,b i*(x i)^j)=uniformMean z (X^j))
    (seed : ∀ j:Nat,j<5→(∑ i:Fin 8,(b i*g i)*(x i)^j)=0)
    (g0 : g 0=1) (g1 : g 1=anchorPairOffset u) (g2 : g 2=anchorPairOffset u)
    (mask : (originMask a r).eval c=0) : originDefect z a r=0 := by
  simpa only [mask,zero_mul,mul_zero,add_zero] using
    literal_origin_correction z u a c r x b g hx mass seed g0 g1 g2

#print axioms literal_origin_correction
#print axioms literal_origin_of_masked_center

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
