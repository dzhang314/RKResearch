module
public import SDIRKSevenAALeaderActual
public import SDIRKSevenCoefficientResultant
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.Certified.CoefficientResultant
open RKResearch.Certified.Graded.SDIRKSeven.Border
open TowerVector (ure ure_cons)
open scoped BigOperators
open scoped Matrix

noncomputable section
set_option maxRecDepth 4096

/-- Transpose the literal coefficient tape, keeping R = ℤ[S] as
coefficient ring for the fixed-size resultant in z. -/
def readZColumn (rows : List (List Int)) (j : Nat) : ℤ[X] :=
  polyList (rows.map (fun r=>(r[j]?).getD 0))

def primaryInZ (j : Fin 31) : ℤ[X] := readZColumn primaryFCoeffs j.val
def secondaryInZ (j : Fin 93) : ℤ[X] := readZColumn secondaryHCoeffs j.val

/-- The integral nominal z-resultant in S. No determinant is unfolded in
Lean for the common-root implication. -/
def aaJointResultant : ℤ[X] := fixedResultant primaryInZ secondaryInZ

/-- Degree of the literal determinant is controlled by the sum of row
bounds, not by enumerating its permutations. -/
theorem natDegree_det_le_row {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R[X]) (b : ι→Nat) (h : ∀ i j,(M i j).natDegree≤b i) :
    M.det.natDegree≤∑ i,b i := by
  rw [←Matrix.det_transpose M,Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  calc
    (Equiv.Perm.sign σ • ∏ i,M.transpose (σ i) i).natDegree ≤
        (∏ i,M.transpose (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with k|k
      · rw [k,one_smul]
      · rw [k,Units.neg_smul,one_smul,natDegree_neg]
    _ ≤ ∑ i,(M.transpose (σ i) i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i,b i := Finset.sum_le_sum (fun i _=>h i (σ i))

theorem fixedResultant_degree_bound {R : Type*} [CommRing R] {d e : Nat}
    (f : Fin (d+1)→R[X]) (g : Fin (e+1)→R[X]) (nf ng : Nat)
    (hf : ∀ i,(f i).natDegree≤nf) (hg : ∀ i,(g i).natDegree≤ng) :
    (fixedResultant f g).natDegree≤d*ng+e*nf := by
  let b : Fin (d+e)→Nat := fun i=>i.addCases (fun _=>ng) (fun _=>nf)
  have hh : ∀ i j,(fixedSylvester f g i j).natDegree≤b i := by
    intro i j
    induction i using Fin.addCases with
    | left i =>
      simp only [fixedSylvester,b,Fin.addCases_left]
      unfold shiftedCoeff
      split
      · apply hg
      · simp
    | right i =>
      simp only [fixedSylvester,b,Fin.addCases_right]
      unfold shiftedCoeff
      split
      · apply hf
      · simp
  have hs : (∑ i,b i)=d*ng+e*nf := by simp [b,Fin.sum_univ_add]
  exact (natDegree_det_le_row (fixedSylvester f g) b hh).trans_eq hs

theorem aaJointResultant_degree_le : aaJointResultant.natDegree≤1818 := by
  have Fd (i : Fin 31) : (primaryInZ i).natDegree≤9 := by
    apply (polyList_degree _).trans
    rw [List.length_map]
    decide
  have Hd (i : Fin 93) : (secondaryInZ i).natDegree≤33 := by
    apply (polyList_degree _).trans
    rw [List.length_map]
    decide
  exact fixedResultant_degree_bound primaryInZ secondaryInZ 9 33 Fd Hd

variable {K : Type*} [CommRing K]
local instance : Arithmetic K := ringArith K

theorem sum_padded_coeff_eval (n : Nat) (z : K) (row : List Int) (h : row.length≤n) :
    (∑ i : Fin n, (((row[i.val]?).getD 0:Int):K)*z^i.val) =
      ure (fun c:Int=>(c:K)) z row := by
  induction n generalizing row with
  | zero =>
    have e : row=[] := List.length_eq_zero_iff.mp (by omega)
    simp [e,ure]
  | succ n ih =>
    cases row with
    | nil => simp [ure]
    | cons x row =>
      rw [Fin.sum_univ_succ]
      change (x:K)*z^0+(∑ i : Fin n, (((row[i.val]?).getD 0:Int):K)*z^(i.val+1))=
        (x:K)+z*ure (fun c:Int=>(c:K)) z row
      simp only [pow_zero,mul_one,pow_succ,←mul_assoc,←Finset.sum_mul]
      rw [ih row (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using h)]
      ring

theorem sum_transpose_tape (n : Nat) (rows : List (List Int)) (s z : K)
    (h : ∀ row ∈ rows,row.length≤n) :
    (∑ i : Fin n, (readZColumn rows i.val).eval₂ (Int.castRingHom K) s*z^i.val)=
      ure (fun row=>ure (fun c:Int=>(c:K)) z row) s rows := by
  induction rows with
  | nil => simp [readZColumn,polyList,ure]
  | cons r rows ih =>
    have rh : r.length≤n := h r (by simp)
    have htail : ∀ x ∈ rows,x.length≤n := fun x hx=>h x (by simp [hx])
    have read (i : Fin n) : (readZColumn (r::rows) i.val).eval₂ (Int.castRingHom K) s=
        (((r[i.val]?).getD 0:Int):K)+s*(readZColumn rows i.val).eval₂ (Int.castRingHom K) s := by
      simp only [readZColumn,polyList_eval,List.map_cons,ure_cons]
      rfl
    simp only [read,ure_cons,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [sum_padded_coeff_eval n z r rh,ih htail]

theorem primary_column_bound : ∀ r∈primaryFCoeffs,r.length≤31 := by
  have h : primaryFCoeffs.all (fun r=>decide (r.length≤31))=true := by decide
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem secondary_column_bound : ∀ r∈secondaryHCoeffs,r.length≤93 := by
  have h : secondaryHCoeffs.all (fun r=>decide (r.length≤93))=true := by decide
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem ure_bihorner (rows : List (List Int)) (z s : K) :
    ure (fun row=>ure (fun c:Int=>(c:K)) z row) s rows=bihorner z s rows := by
  induction rows with
  | nil => simp [ure,bihorner]
  | cons r rows ih =>
    change ure (fun c:Int=>(c:K)) z r+s*ure (fun row=>ure (fun c:Int=>(c:K)) z row) s rows=
      horner z r+s*bihorner z s rows
    rw [ih,ure_horner]

theorem primaryInZ_read (s z : K) :
    evalCoeffs (n:=30) (fun j=>(primaryInZ j).eval₂ (Int.castRingHom K) s) z=aaProjectionF s z := by
  unfold evalCoeffs primaryInZ
  rw [sum_transpose_tape 31 _ s z primary_column_bound]
  rw [←primaryF_read z s,coeffBivMap_apply]
  simp only [coeffEval,ure]

theorem secondaryInZ_read (s z : K) :
    evalCoeffs (n:=92) (fun j=>(secondaryInZ j).eval₂ (Int.castRingHom K) s) z=aaProjectionH z s := by
  unfold evalCoeffs secondaryInZ
  rw [sum_transpose_tape 93 _ s z secondary_column_bound,ure_bihorner]
  rfl

/-- The exact fixed-size projection, including both possible degree drops.
This is the handoff to a finite fiber proof, not an arithmetic receipt. -/
theorem aa_joint_resultant_zero (s z : K) (f : aaProjectionF s z=0) (h : aaProjectionH z s=0) :
    aaJointResultant.eval₂ (Int.castRingHom K) s=0 := by
  let ev := eval₂RingHom (Int.castRingHom K) s
  have hf := (primaryInZ_read s z).trans f
  have hh := (secondaryInZ_read s z).trans h
  have e := fixedResultant_eq_zero_of_common_root
    (fun j=>ev (primaryInZ j)) (fun j=>ev (secondaryInZ j)) (by decide : 0<30+92) z hf hh
  rw [fixedResultant_map] at e
  exact e

section Guard

variable {F : Type*} [Field F]

/-- Shift factors need exact divisibility before stripping. This lemma
keeps that forthcoming proof as an explicit polynomial identity. -/
def aaJointStrip : ℤ[X] := X^40*(X-1)^6*(X-3)^10*(X-4)^5

theorem aaJointStrip_monic : aaJointStrip.Monic := by
  have h1 : ((X:ℤ[X])-1).Monic := monic_X_sub_C 1
  have h3 : ((X:ℤ[X])-3).Monic := monic_X_sub_C 3
  have h4 : ((X:ℤ[X])-4).Monic := monic_X_sub_C 4
  exact (((monic_X_pow 40).mul (h1.pow 6)).mul (h3.pow 10)).mul (h4.pow 5)

def aaJointQuotient : ℤ[X] := aaJointResultant /ₘ aaJointStrip

/-- The modular quotient needs only a modular determinant and monic division.
The true integral G-divisibility is a separate theorem, not a reduction test. -/
theorem aaJointQuotient_map {R : Type*} [CommRing R] (ρ : ℤ→+*R) :
    aaJointQuotient.map ρ=
      (fixedResultant (fun j=>(primaryInZ j).map ρ) (fun j=>(secondaryInZ j).map ρ)) /ₘ aaJointStrip.map ρ := by
  rw [aaJointQuotient,map_divByMonic ρ aaJointStrip_monic]
  have e := fixedResultant_map (Polynomial.mapRingHom ρ) primaryInZ secondaryInZ
  exact congrArg (fun p=>p /ₘ aaJointStrip.map ρ) e.symm

/-- An exact checked quotient, once supplied, receives the actual root.
The four-sum exclusion, rather than modular nonvanishing, pays the guard. -/
theorem aa_joint_quotient_zero (q : ℤ[X]) (id : aaJointResultant=aaJointStrip*q) (s z : F)
    (hn : ¬aaSmallSum s) (f : aaProjectionF s z=0) (h : aaProjectionH z s=0) :
    q.eval₂ (Int.castRingHom F) s=0 := by
  have res := aa_joint_resultant_zero s z f h
  rw [id,eval₂_mul] at res
  have a : s≠0 := fun e=>hn (Or.inl e)
  have b : s≠1 := fun e=>hn (Or.inr (Or.inl e))
  have c : s≠3 := fun e=>hn (Or.inr (Or.inr (Or.inl e)))
  have d : s≠4 := fun e=>hn (Or.inr (Or.inr (Or.inr e)))
  have nz : aaJointStrip.eval₂ (Int.castRingHom F) s≠0 := by
    simp only [aaJointStrip,eval₂_mul,eval₂_pow,eval₂_X,eval₂_sub,eval₂_one,
      eval₂_ofNat]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ (sub_ne_zero.mpr b)))
      (pow_ne_zero _ (sub_ne_zero.mpr c))) (pow_ne_zero _ (sub_ne_zero.mpr d))
  exact (mul_eq_zero.mp res).resolve_left nz

theorem aa_joint_quotient_zero_of_dvd (d : aaJointStrip∣aaJointResultant) (s z : F)
    (hn : ¬aaSmallSum s) (f : aaProjectionF s z=0) (h : aaProjectionH z s=0) :
    aaJointQuotient.eval₂ (Int.castRingHom F) s=0 := by
  have hdiv := modByMonic_add_div aaJointResultant aaJointStrip
  rw [(modByMonic_eq_zero_iff_dvd aaJointStrip_monic).mpr d,zero_add] at hdiv
  exact aa_joint_quotient_zero aaJointQuotient hdiv.symm s z hn f h

variable [CharZero F]

theorem aa_actual_joint_resultant_of_spectral_read (primary : primaryCoeffPassed=true) (leader : leaderAllPassed=true)
    {z u v : F} (point : AAAlgebraicPoint z u v) (hs : AAGenericSpectralRead z u v) :
    aaJointResultant.eval₂ (Int.castRingHom F) (u+v)=0 :=
  aa_joint_resultant_zero (u+v) z hs.primary (aa_secondary_exact_of_spectral_read primary leader point hs)

theorem aa_actual_joint_quotient_of_spectral_read (primary : primaryCoeffPassed=true) (leader : leaderAllPassed=true)
    (d : aaJointStrip∣aaJointResultant) {z u v : F} (point : AAAlgebraicPoint z u v)
    (hs : AAGenericSpectralRead z u v) : aaJointQuotient.eval₂ (Int.castRingHom F) (u+v)=0 :=
  aa_joint_quotient_zero_of_dvd d (u+v) z hs.noFixedSum hs.primary
    (aa_secondary_exact_of_spectral_read primary leader point hs)

end Guard

#print axioms aaJointResultant_degree_le
#print axioms aaJointQuotient_map
#print axioms aa_actual_joint_resultant_of_spectral_read
#print axioms aa_actual_joint_quotient_of_spectral_read
#print axioms aa_joint_resultant_zero
#print axioms aa_joint_quotient_zero

end
end RKResearch.Certified.MixedResidue.AAFour
end
