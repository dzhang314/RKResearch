module
public import SDIRKSevenLiteralAnchorPolys
public import SDIRKSevenLiteralFourthCardinals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Literal cardinal data enter the one-determinant anchor -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Polynomial
open RKResearch.Certified.SDIRKSeven.Anchored
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def anchorK (z v x : K) : K := arithmeticH v (z-x)/arithmeticH v 1

def anchorG (z v x : K) : K := arithAdvanceRead v (z-x)

def anchorE (z v x : K) : K := arithFourthAffine v (z-x)

def fixedRear (z v : K) : Fin 3 → K := fun i => z-1-((2:K)-(i.val:K))*v

def anchorDeltaAlpha (z v _a c : K) (r : Fin 3→K) : K :=
  seamAlpha r (fun i => anchorK z v (r i)) c (anchorE z v c) (anchorG z v c)

def anchorEta (z v a c : K) (r : Fin 3→K) : K :=
  -seamBeta r (fun i => anchorK z v (r i)) (fun i => anchorSlope z a c r i.succ)
    c (anchorE z v c) (anchorG z v c) (anchorSlope z a c r 0) /
      anchorDeltaAlpha z v a c r

def anchorDet (z v a c : K) (r : Fin 3→K) : K :=
  let η := anchorEta z v a c r
  sampleDet
    (fun i => anchorK z v (r i)*anchorOffset z a c r i.succ)
    (slopeSamples (fun i => anchorK z v (r i)) (fun i => anchorSlope z a c r i.succ) η)
    (fun i => frontSlope (anchorB z a c r) (anchorD z a c r) η (r i))

def AnchoredFiniteGate (z v a c : K) (r : Fin 3→K) : Prop :=
  anchorDeltaAlpha z v a c r≠0 ∧ anchorDet z v a c r≠0

omit [CharZero K] in
private theorem eval_rearG (z v x : K) :
    (rearGPolynomial z v).eval x=anchorG z v x := by
  norm_num [rearGPolynomial,polyAt,anchorG,arithAdvanceRead,cubicRead,eval_finsetSum,
    eval_mul,eval_pow,eval_C,eval_X,eval_sub,Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

private theorem eval_rearH (z v x : K) :
    (rearHPolynomial z v).eval x=arithmeticH v (z-x) := by
  norm_num [rearHPolynomial,polyAt,arithmeticH,arithmeticCoeffs,eval_finsetSum,
    eval_mul,eval_pow,eval_C,eval_X,eval_sub,Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

private theorem rear_deg {n d : ℕ} (z : K) (f : Fin n→K) (h : ∀ i : Fin n,i.val≤d) :
    (polyAt f (C z-X)).natDegree≤d := by
  unfold polyAt
  apply natDegree_sum_le_of_forall_le
  intro i _
  have hd : (C z-X : K[X]).natDegree≤1 :=
    (natDegree_sub_le (C z) X).trans (by simp)
  exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le _ hd).trans (by simpa using h i))

omit [CharZero K] in
private theorem anchor_moment_four (z a c : K) (r : Fin 3→K)
    (distinct : Function.Injective (anchorFour c r)) (P : K[X]) (hp : P.natDegree≤3) :
    pushedAnchor z a P = anchorOmega z a c r 0*P.eval c+
      ∑ i : Fin 3,anchorOmega z a c r i.succ*P.eval (r i) := by
  have deg : P.degree < ((Finset.univ : Finset (Fin 4)).card : WithBot ℕ) := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (degree_le_natDegree (p:=P)) (by exact_mod_cast (show P.natDegree<4 by omega))
  have e := literal_cardinal_functional (anchorFour c r) distinct (pushedAnchor z a) P deg
  rw [Fin.sum_univ_succ] at e
  simpa only [anchorFour,Fin.cons_zero,Fin.cons_succ,anchorOmega,mul_comm] using e

theorem actual_four_site_shifted_rows {z v a c : K} {r : Fin 3→K}
    (hC : ScalarCrossContacts z a c zeroCausalCoeffs (arithmeticCoeffs v))
    (distinct : Function.Injective (anchorFour c r)) :
    anchorOmega z a c r 0*anchorG z v c+
      (∑ i : Fin 3,anchorOmega z a c r i.succ*anchorG z v (r i))=0 ∧
      (∑ i : Fin 3,(r i-c)*(anchorOmega z a c r i.succ*anchorK z v (r i)))=0 := by
  obtain ⟨g,k⟩ := anchored_paid_shifted_moments hC
  have dg : (rearGPolynomial z v).natDegree≤3 := rear_deg z _ (fun i => by have :=i.isLt; omega)
  have gg := anchor_moment_four z a c r distinct (rearGPolynomial z v) dg
  rw [g] at gg
  simp only [eval_rearG] at gg
  refine ⟨gg.symm,?_⟩
  let P : K[X] := (X-C c)*(C (arithmeticH v 1)⁻¹*rearHPolynomial z v)
  have dh : (rearHPolynomial z v).natDegree≤2 := rear_deg z _ (fun i => by have :=i.isLt; omega)
  have dP : P.natDegree≤3 := by
    change (((X-C c)*(C (arithmeticH v 1)⁻¹*rearHPolynomial z v)) : K[X]).natDegree≤1+2
    exact natDegree_mul_le_of_le (natDegree_X_sub_C_le c) ((natDegree_C_mul_le _ _).trans dh)
  have zP : pushedAnchor z a P=0 := by
    have e : P=C (arithmeticH v 1)⁻¹*((X-C c)*rearHPolynomial z v) := by unfold P; ring
    rw [e,C_mul',map_smul,k,smul_zero]
  have f (x : K) : P.eval x=(x-c)*anchorK z v x := by
    unfold P anchorK
    rw [eval_mul,eval_sub,eval_X,eval_C,eval_mul,eval_C,eval_rearH,div_eq_mul_inv]
    ring
  have ee := anchor_moment_four z a c r distinct P dP
  rw [zP,f c,sub_self,zero_mul,mul_zero,zero_add] at ee
  rw [ee]
  apply Finset.sum_congr rfl
  intro i _
  rw [f]
  ring

abbrev anchorReadSite (i : Fin 3) : Fin 8 := (i.succ).natAdd 4

set_option maxHeartbeats 4800000 in
/-- Full native scalar closure for the literal chart, conditional only on
the finite two-unit gate and on the ordinary-order reads already proved
in the companion native ingress. -/
theorem no_literal_anchor_of_finite
    (z v u a c σ lam : K) (r : Fin 3→K) (b g : Fin 8→K) (p : K[X])
    (hp : p.degree<3) (tne : anchorPairOffset u≠0) (hne : σ≠0)
    (distinct : Function.Injective (anchorChart u a c r))
    (hC : ScalarCrossContacts z a c zeroCausalCoeffs (arithmeticCoeffs v))
    (g0 : g 0=1) (g1 : g 1=anchorPairOffset u) (g2 : g 2=anchorPairOffset u)
    (gRear : ∀ i : Fin 3,g (anchorReadSite i)=σ*anchorK z v (r i))
    (delta : ∀ i : Fin 3,anchorG z v (r i)+anchorE z v (r i)*anchorK z v (r i)=0)
    (hB : ∀ i, b i*cardinalDen (anchorChart u a c r) i=
      uniformMean z (cardinalPoly (anchorChart u a c r) i)+lam)
    (hP : ∀ i, p.eval (anchorChart u a c r i)=
      (b i*g i)*cardinalDen (anchorChart u a c r) i)
    (hc : anchorE z v c*p.eval c+σ*anchorG z v c*
      (uniformMean z (cardinalPoly (anchorChart u a c r) 4)+lam)=0)
    (fin : AnchoredFiniteGate z v a c r) : False := by
  let t := anchorPairOffset u
  let η := (lam+anchorWOne z a c r)/t
  let B := anchorB z a c r
  let d := anchorD z a c r
  let Θ := anchorOmega z a c r
  let k := fun i : Fin 3 => anchorK z v (r i)
  let G := fun i : Fin 3 => anchorG z v (r i)
  let E := fun i : Fin 3 => anchorE z v (r i)
  let V := fun i : Fin 3 => anchorSlope z a c r i.succ
  let q := fun i : Fin 3 => p.coeff i.val
  have av (x : K) : p.eval x=quadValue q x := quadratic_eval_coeffs p hp x
  have masses (i : Fin 8) :
      quadValue q (anchorChart u a c r i)=g i*
        (uniformMean z (cardinalPoly (anchorChart u a c r) i)+lam) := by
    rw [←av,hP,←hB]; ring
  have lamEq : lam=t*η-anchorWOne z a c r := by
    unfold η
    rw [mul_comm t,div_mul_cancel₀ _ tne]
    ring
  have head0 : quadValue q 1=t*(B+η) := by
    have e := masses 0
    rw [anchorChart_head₀,g0,anchored_origin_mean,lamEq] at e
    linear_combination e
  have head1 : quadValue q (1+u)=t*(B+d*((1+u)-1)+t*η) := by
    have e := masses 1
    rw [anchorChart_head₁,g1,(anchored_variable_means z u a c r).1,lamEq] at e
    linear_combination e
  have head2 : quadValue q (3-u)=t*(B+d*((3-u)-1)+t*η) := by
    have e := masses 2
    rw [anchorChart_head₂,g2,(anchored_variable_means z u a c r).2,lamEq] at e
    linear_combination e
  have hx : anchorPoly (1+u)+t=0 := by unfold anchorPoly t anchorPairOffset; ring
  have hy : anchorPoly (3-u)+t=0 := by unfold anchorPoly t anchorPairOffset; ring
  have n01 : (1:K)≠1+u := fun h => (by decide : (0:Fin 8)≠1)
    (distinct (by simpa only [anchorChart_head₀,anchorChart_head₁] using h))
  have n02 : (1:K)≠3-u := fun h => (by decide : (0:Fin 8)≠2)
    (distinct (by simpa only [anchorChart_head₀,anchorChart_head₂] using h))
  have n12 : (1+u:K)≠3-u := fun h => (by decide : (1:Fin 8)≠2)
    (distinct (by simpa only [anchorChart_head₁,anchorChart_head₂] using h))
  have fourDistinct : Function.Injective (anchorFour c r) := by
    intro i j h
    have e : anchorChart u a c r (i.natAdd 4)=anchorChart u a c r (j.natAdd 4) := by
      simpa only [anchorChart_fixed] using h
    apply Fin.ext
    have r0 := congrArg Fin.val (distinct e)
    change 4+i.val=4+j.val at r0
    omega
  have rearDistinct : Function.Injective r := by
    intro i j h
    have e : anchorFour c r i.succ=anchorFour c r j.succ := h
    have ee := congrArg Fin.val (fourDistinct e)
    apply Fin.ext
    change i.val+1=j.val+1 at ee
    omega
  have hF := anchored_offsets z a c r fourDistinct
  have hc4 : anchorE z v c*quadValue q c+σ*anchorG z v c*
      (centerOffset r c 1 (Θ 0)+t*(anchorSlope z a c r 0+η))=0 := by
    change anchorE z v c*p.eval c+σ*anchorG z v c*
      (uniformMean z (cardinalPoly (anchorChart u a c r) ((0:Fin 4).natAdd 4))+lam)=0 at hc
    rw [av,anchored_fixed_mean,hF.1,lamEq] at hc
    linear_combination hc
  have hRear (i : Fin 3) :
      quadValue q (r i)=σ*(k i*rearOffset r c 1 (fun j => Θ j.succ) i+t*slopeSamples k V η i) := by
    have e := masses (anchorReadSite i)
    rw [gRear i,anchorReadSite,anchorChart_fixed] at e
    rw [anchored_fixed_mean,hF.2 i,lamEq] at e
    change quadValue q (r i)=_ at e
    unfold slopeSamples V
    linear_combination e
  obtain ⟨rg,rk⟩ := actual_four_site_shifted_rows hC fourDistinct
  have affine (i : Fin 3) :
      E i=anchorE z v c+(-arithFourthSlope v)*(r i-c) := by
    unfold E anchorE arithFourthAffine
    ring
  obtain ⟨alpha,gate⟩ := fin
  have gate' :
      sampleDet (fun i => k i*rearOffset r c 1 (fun j => Θ j.succ) i)
        (slopeSamples k V (anchorEta z v a c r))
        (fun i => frontSlope B d (anchorEta z v a c r) (r i))≠0 := by
    unfold anchorDet at gate
    dsimp only [B,d,k,V,Θ]
    simp_rw [← hF.2] 
    exact gate
  exact no_anchored_distinct_quadratic q r (fun i => Θ i.succ) k G E V
    rearDistinct (1+u) (3-u) c (Θ 0) (anchorG z v c) (anchorE z v c) (-arithFourthSlope v)
    (anchorSlope z a c r 0) B d t η σ tne hne n01 n02 n12 hx hy
    head0 head1 head2 rg rk affine delta hRear hc4 alpha gate'

#print axioms actual_four_site_shifted_rows
#print axioms no_literal_anchor_of_finite

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
