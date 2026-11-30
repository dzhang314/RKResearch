module
public import SDIRKSevenAnchoredCenterMoments
public import SDIRKSevenAnchoredRearSamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Literal anchor-cardinal bookkeeping without a fictitious s=2 node -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Polynomial
open RKResearch.Certified.SDIRKSeven.Anchored
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]

def anchorPairOffset (u : K) : K := (1+u)*(3-u)-2

def anchorFour (c : K) (r : Fin 3→K) : Fin 4→K := Fin.cons c r

def anchorChart (u a c : K) (r : Fin 3→K) : Fin 8→K :=
  Fin.append (![1,1+u,3-u,a] : Fin 4→K) (anchorFour c r)

@[simp] theorem anchorChart_head₀ (u a c : K) (r : Fin 3→K) : anchorChart u a c r 0=1 := by
  change Fin.append (![1,1+u,3-u,a] : Fin 4→K) (anchorFour c r) ((0:Fin 4).castAdd 4)=_
  rw [Fin.append_left]; rfl

@[simp] theorem anchorChart_head₁ (u a c : K) (r : Fin 3→K) : anchorChart u a c r 1=1+u := by
  change Fin.append (![1,1+u,3-u,a] : Fin 4→K) (anchorFour c r) ((1:Fin 4).castAdd 4)=_
  rw [Fin.append_left]; rfl

@[simp] theorem anchorChart_head₂ (u a c : K) (r : Fin 3→K) : anchorChart u a c r 2=3-u := by
  change Fin.append (![1,1+u,3-u,a] : Fin 4→K) (anchorFour c r) ((2:Fin 4).castAdd 4)=_
  rw [Fin.append_left]; rfl

@[simp] theorem anchorChart_fixed (u a c : K) (r : Fin 3→K) (i : Fin 4) :
    anchorChart u a c r (i.natAdd 4)=anchorFour c r i := by
  rw [anchorChart,Fin.append_right]

def fullNodal {n : ℕ} (x : Fin n→K) : K[X] := Lagrange.nodal Finset.univ x

def erasedNodal {n : ℕ} (x : Fin n→K) (i : Fin n) : K[X] :=
  Lagrange.nodal (Finset.univ.erase i) x

private theorem full_split {n : ℕ} (x : Fin n→K) (i : Fin n) :
    fullNodal x=(X-C (x i))*erasedNodal x i :=
  Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ i)

private theorem erased_from_full {n : ℕ} (x : Fin n→K) (i : Fin n) (P : K[X])
    (h : fullNodal x=(X-C (x i))*P) : erasedNodal x i=P :=
  mul_left_cancel₀ (X_sub_C_ne_zero _) ((full_split x i).symm.trans h)

def fixedPolyFive (a c : K) (r : Fin 3→K) : K[X] :=
  (X-C a)*fullNodal (anchorFour c r)

def fixedPolySix (a c : K) (r : Fin 3→K) : K[X] :=
  (X-C 1)*fixedPolyFive a c r

private theorem pair_poly (u : K) :
    (X-C (1+u))*(X-C (3-u))=anchorPolynomial+C (anchorPairOffset u) := by
  simp only [anchorPolynomial,anchorPairOffset,map_add,map_sub,map_mul,map_one,map_ofNat]
  ring

private theorem full_chart (u a c : K) (r : Fin 3→K) :
    fullNodal (anchorChart u a c r) =
      (anchorPolynomial+C (anchorPairOffset u))*fixedPolySix a c r := by
  simp only [fullNodal,Lagrange.nodal_eq]
  rw [Fin.prod_univ_add (a:=4) (b:=4)]
  simp only [anchorChart,Fin.append_left,Fin.append_right,fixedPolySix,fixedPolyFive,fullNodal,
    Lagrange.nodal_eq]
  rw [←pair_poly]
  have e : (∏ i : Fin 4,(X-C ((![1,1+u,3-u,a] : Fin 4→K) i))) =
      (X-C 1)*(X-C (1+u))*(X-C (3-u))*(X-C a) := by
    simp only [Fin.prod_univ_succ]
    norm_num
    ring
  rw [e]
  ring

private theorem card_origin (u a c : K) (r : Fin 3→K) :
    cardinalPoly (anchorChart u a c r) 0=
      (anchorPolynomial+C (anchorPairOffset u))*fixedPolyFive a c r := by
  change erasedNodal (anchorChart u a c r) 0=_
  apply erased_from_full
  rw [full_chart,anchorChart_head₀,fixedPolySix]
  ring

private theorem card_left_variable (u a c : K) (r : Fin 3→K) :
    cardinalPoly (anchorChart u a c r) 1=(X-C (3-u))*fixedPolySix a c r := by
  change erasedNodal (anchorChart u a c r) 1=_
  apply erased_from_full
  rw [full_chart,anchorChart_head₁,←pair_poly]
  ring

private theorem card_right_variable (u a c : K) (r : Fin 3→K) :
    cardinalPoly (anchorChart u a c r) 2=(X-C (1+u))*fixedPolySix a c r := by
  change erasedNodal (anchorChart u a c r) 2=_
  apply erased_from_full
  rw [full_chart,anchorChart_head₂,←pair_poly]
  ring

private theorem card_fixed (u a c : K) (r : Fin 3→K) (i : Fin 4) :
    cardinalPoly (anchorChart u a c r) (i.natAdd 4)=
      (anchorPolynomial+C (anchorPairOffset u))*(X-C 1)*(X-C a)*erasedNodal (anchorFour c r) i := by
  change erasedNodal (anchorChart u a c r) (i.natAdd 4)=_
  apply erased_from_full
  rw [full_chart,anchorChart_fixed,fixedPolySix,fixedPolyFive,full_split (anchorFour c r) i]
  ring

def anchorWOne (z a c : K) (r : Fin 3→K) : K :=
  pushedAnchor z a (fullNodal (anchorFour c r))

def anchorB (z a c : K) (r : Fin 3→K) : K := uniformMean z (fixedPolyFive a c r)

def anchorD (z a c : K) (r : Fin 3→K) : K := uniformMean z (fixedPolySix a c r)

def anchorSlope (z a c : K) (r : Fin 3→K) (i : Fin 4) : K :=
  uniformMean z ((X-C 1)*(X-C a)*erasedNodal (anchorFour c r) i)

def anchorOffset (z a c : K) (r : Fin 3→K) (i : Fin 4) : K :=
  (anchorFour c r i-1)*pushedAnchor z a (erasedNodal (anchorFour c r) i)

def anchorOmega (z a c : K) (r : Fin 3→K) (i : Fin 4) : K :=
  pushedAnchor z a (Lagrange.basis Finset.univ (anchorFour c r) i)

theorem anchored_origin_mean (z u a c : K) (r : Fin 3→K) :
    uniformMean z (cardinalPoly (anchorChart u a c r) 0)=
      anchorWOne z a c r+anchorPairOffset u*anchorB z a c r := by
  rw [card_origin,add_mul,map_add,C_mul',map_smul,smul_eq_mul]
  have e : anchorPolynomial*fixedPolyFive a c r=
      shiftedAnchor a*fullNodal (anchorFour c r) := by
    unfold shiftedAnchor fixedPolyFive
    ring
  rw [e]
  rfl

/-- Exact variable-head cardinals, already anchored. No interpolation
at a root of P₂, and no denominator (t−1), is introduced. -/
theorem anchored_variable_means (z u a c : K) (r : Fin 3→K) :
    uniformMean z (cardinalPoly (anchorChart u a c r) 1)=
      anchorWOne z a c r+anchorB z a c r+anchorD z a c r*((1+u)-1) ∧
    uniformMean z (cardinalPoly (anchorChart u a c r) 2)=
      anchorWOne z a c r+anchorB z a c r+anchorD z a c r*((3-u)-1) := by
  have generic (q : K) :
      (X-C (4-q))*fixedPolySix a c r =
      shiftedAnchor a*fullNodal (anchorFour c r)+fixedPolyFive a c r+
        C (q-1)*fixedPolySix a c r := by
    unfold fixedPolySix fixedPolyFive shiftedAnchor anchorPolynomial
    simp only [map_sub,map_one,map_ofNat]
    ring
  have ev (q : K) :
      uniformMean z ((X-C (4-q))*fixedPolySix a c r)=
        anchorWOne z a c r+anchorB z a c r+anchorD z a c r*(q-1) := by
    rw [generic,map_add,map_add,C_mul',map_smul,smul_eq_mul]
    unfold anchorWOne anchorB anchorD
    rw [pushedAnchor_apply,mul_comm (q-1)]
  rw [card_left_variable,card_right_variable]
  have e₁ : 3-u=4-(1+u) := by ring
  have e₂ : 1+u=4-(3-u) := by ring
  exact ⟨e₁.symm ▸ ev (1+u),e₂.symm ▸ ev (3-u)⟩

/-- The actual fixed-site read is affine in the real head parameter
t=s−2. Its constant contains only the four physical labels. -/
theorem anchored_fixed_mean (z u a c : K) (r : Fin 3→K) (i : Fin 4) :
    uniformMean z (cardinalPoly (anchorChart u a c r) (i.natAdd 4))=
      anchorWOne z a c r+anchorOffset z a c r i+anchorPairOffset u*anchorSlope z a c r i := by
  rw [card_fixed]
  have e : (anchorPolynomial+C (anchorPairOffset u))*(X-C 1)*(X-C a)*
      erasedNodal (anchorFour c r) i =
      shiftedAnchor a*fullNodal (anchorFour c r)+
        C (anchorFour c r i-1)*(shiftedAnchor a*erasedNodal (anchorFour c r) i)+
        C (anchorPairOffset u)*((X-C 1)*(X-C a)*erasedNodal (anchorFour c r) i) := by
    rw [full_split (anchorFour c r) i,shiftedAnchor,map_sub]
    ring
  rw [e,map_add,map_add,C_mul',map_smul,C_mul',map_smul]
  rfl

private theorem omega_den (z a c : K) (r : Fin 3→K)
    (distinct : Function.Injective (anchorFour c r)) (i : Fin 4) :
    pushedAnchor z a (erasedNodal (anchorFour c r) i)=
      (erasedNodal (anchorFour c r) i).eval (anchorFour c r i)*anchorOmega z a c r i := by
  let x := anchorFour c r
  have nz : (erasedNodal x i).eval (x i)≠0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro j hj eq
    exact (Finset.mem_erase.mp hj).1 (distinct eq.symm)
  have e : Lagrange.basis Finset.univ x i=
      C ((erasedNodal x i).eval (x i))⁻¹*erasedNodal x i := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (hi:=Finset.mem_univ i),
      ←Lagrange.nodal_erase_eq_nodal_div (hi:=Finset.mem_univ i),
      Lagrange.nodalWeight_eq_eval_nodal_erase_inv]
    -- Constant coefficients commute with taking a field inverse before C.
    rfl
  unfold anchorOmega
  change pushedAnchor z a (erasedNodal x i)=
    (erasedNodal x i).eval (x i)*pushedAnchor z a (Lagrange.basis Finset.univ x i)
  rw [e,C_mul',map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ nz,one_mul]

private theorem full_four_nodal (c : K) (r : Fin 3→K) :
    fullNodal (anchorFour c r)=(X-C c)*fullNodal r := by
  simp only [fullNodal,Lagrange.nodal_eq]
  rw [Fin.prod_univ_succ]
  simp [anchorFour]

private theorem erased_four_center (c : K) (r : Fin 3→K) :
    erasedNodal (anchorFour c r) 0=fullNodal r := by
  apply erased_from_full
  simpa [anchorFour] using full_four_nodal c r

private theorem erased_four_rear (c : K) (r : Fin 3→K) (i : Fin 3) :
    erasedNodal (anchorFour c r) i.succ=(X-C c)*erasedNodal r i := by
  apply erased_from_full
  rw [full_four_nodal,full_split r i]
  simp only [anchorFour,Fin.cons_succ]
  ring

private theorem eval_three_nodal (c : K) (r : Fin 3→K) :
    (fullNodal r).eval c=rearNodal r c := by
  rw [fullNodal,Lagrange.eval_nodal]
  simp only [Fin.prod_univ_succ]
  norm_num [rearNodal]
  ring

private theorem eval_three_erase (r : Fin 3→K) (i : Fin 3) :
    (erasedNodal r i).eval (r i)=rearDen r i := by
  rw [erasedNodal,Lagrange.eval_nodal]
  fin_cases i
  · change (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase 0, (r 0-r j))=rearDen r 0
    rw [show (Finset.univ : Finset (Fin 3)).erase 0={1,2} by decide]
    norm_num [rearDen,Finset.prod_pair]
  · change (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase 1, (r 1-r j))=rearDen r 1
    rw [show (Finset.univ : Finset (Fin 3)).erase 1={0,2} by decide]
    norm_num [rearDen,Finset.prod_pair]
  · change (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase 2, (r 2-r j))=rearDen r 2
    rw [show (Finset.univ : Finset (Fin 3)).erase 2={0,1} by decide]
    norm_num [rearDen,Finset.prod_pair]

/-- The canonical four true sites give exactly the offsets consumed by
the earlier four-site anchored seam. -/
theorem anchored_offsets (z a c : K) (r : Fin 3→K)
    (distinct : Function.Injective (anchorFour c r)) :
    anchorOffset z a c r 0=centerOffset r c 1 (anchorOmega z a c r 0) ∧
    ∀ i : Fin 3, anchorOffset z a c r i.succ=
      rearOffset r c 1 (fun j => anchorOmega z a c r j.succ) i := by
  constructor
  · rw [anchorOffset,omega_den z a c r distinct,erased_four_center,anchorFour,Fin.cons_zero,
      eval_three_nodal,centerOffset]
    ring
  · intro i
    rw [anchorOffset,omega_den z a c r distinct,erased_four_rear]
    simp only [anchorFour,Fin.cons_succ,eval_mul,eval_sub,eval_X,eval_C]
    rw [eval_three_erase,rearOffset]
    ring

#print axioms anchored_variable_means
#print axioms anchored_fixed_mean
#print axioms anchored_offsets

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
