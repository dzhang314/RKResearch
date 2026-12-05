module

public import RKCert.ReviewedNative.IntegralWordPolynomialDegree
public import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section

/-! Read the coefficient at a prescribed degree cap, rather than
the leading coefficient at an unknown degree after cancellation.
The cap is chosen separately for every homogeneous marked pair. -/
namespace RKResearch.Certified.Graded.IntegralWord.CapLead
open Polynomial SmallProjectiveCubicCut

abbrev Letter (R : Type*) [CommRing R] := Option (ℕ×Pair R[X])
abbrev Word (R : Type*) [CommRing R] := List (Letter R)

variable {R : Type*} [CommRing R]

def sourceLetter : Letter R→Option (Pair R[X])
  | none=>none
  | some (_,p)=>some p

def coefficientPair (d : ℕ) (p : Pair R[X]) : Pair R :=
  ⟨p.x.coeff d,p.z.coeff d⟩

def topLetter : Letter R→Option (Pair R)
  | none=>none
  | some (d,p)=>some (coefficientPair d p)

def capSum : Word R→ℕ
  | []=>0
  | none::w=>capSum w
  | some (d,_)::w=>d+capSum w

def Paid : Word R→Prop
  | []=>True
  | none::w=>Paid w
  | some (d,p)::w=>markDegree p≤d ∧ Paid w

theorem capSum_append (w z : Word R) : capSum (w++z)=capSum w+capSum z := by
  induction w with
  | nil=>simp only [List.nil_append,capSum,Nat.zero_add]
  | cons a w ih=>
    cases a with
    | none=>simpa only [List.cons_append,capSum] using ih
    | some a=>obtain ⟨d,p⟩:=a; simp only [List.cons_append,capSum,ih,Nat.add_assoc]

theorem paid_append (w z : Word R) : Paid (w++z)↔Paid w ∧ Paid z := by
  induction w with
  | nil=>simp only [List.nil_append,Paid,true_and]
  | cons a w ih=>
    cases a with
    | none=>simpa only [List.cons_append,Paid] using ih
    | some a=>obtain ⟨d,p⟩:=a; simp only [List.cons_append,Paid,ih,and_assoc]

/-- At the total fixed cap, replace every mark by its two
coefficients at the assigned local cap. Hops keep the same
constant diagonal. No nonzero leading coefficient is needed. -/
theorem flow_top (g : R) (w : Word R) (j : ℕ) (h : Paid w) :
    let p:=flow (C g) (w.map sourceLetter) j
    p.natDegree≤capSum w ∧ p.coeff (capSum w)=flow g (w.map topLetter) j := by
  induction w generalizing j with
  | nil=>
    change ((mass (j+1):R[X])).natDegree≤0 ∧
      ((mass (j+1):R[X])).coeff 0=(mass (j+1):R)
    refine ⟨(natDegree_natCast _).le,?_⟩
    rw [←C_eq_natCast,coeff_C_zero]
  | cons a w ih=>
    let p (n : ℕ) : R[X] := flow (C g) (w.map sourceLetter) n
    let t (n : ℕ) : R := flow g (w.map topLetter) n
    cases a with
    | none=>
      have hw : Paid w := h
      have h0 : (p j).natDegree≤capSum w ∧ (p j).coeff (capSum w)=t j := ih j hw
      have h1 : (p (j+1)).natDegree≤capSum w ∧ (p (j+1)).coeff (capSum w)=t (j+1) :=
        ih (j+1) hw
      change (p (j+1)-C g*p j).natDegree≤capSum w ∧
        (p (j+1)-C g*p j).coeff (capSum w)=t (j+1)-g*t j
      have hd : (C g*p j).natDegree≤capSum w := by
        simpa only [zero_add] using natDegree_mul_le_of_le (natDegree_C g).le h0.1
      refine ⟨by simpa only [max_self] using natDegree_sub_le_of_le h1.1 hd,?_⟩
      rw [coeff_sub,coeff_C_mul,h1.2,h0.2]
    | some a=>
      obtain ⟨d,q⟩:=a
      have hw : markDegree q≤d ∧ Paid w := h
      have h0 : (p j).natDegree≤capSum w ∧ (p j).coeff (capSum w)=t j := ih j hw.2
      have h1 : (p (j+1)).natDegree≤capSum w ∧ (p (j+1)).coeff (capSum w)=t (j+1) :=
        ih (j+1) hw.2
      have hx : q.x.natDegree≤d := (le_max_left _ _).trans hw.1
      have hz : q.z.natDegree≤d := (le_max_right _ _).trans hw.1
      have n : ((j+1:ℕ):R[X])=C ((j+1:ℕ):R) := (C_eq_natCast (j+1)).symm
      change ((((j+1:ℕ):R[X])*q.z)*p (j+1)-q.x*p j).natDegree≤d+capSum w ∧
        ((((j+1:ℕ):R[X])*q.z)*p (j+1)-q.x*p j).coeff (d+capSum w)=
          ((j+1:ℕ):R)*q.z.coeff d*t (j+1)-q.x.coeff d*t j
      rw [n]
      have hd : (C ((j+1:ℕ):R)*q.z).natDegree≤d := by
        simpa only [zero_add] using natDegree_mul_le_of_le (natDegree_C _).le hz
      refine ⟨by
        simpa only [max_self] using natDegree_sub_le_of_le
          (natDegree_mul_le_of_le hd h1.1) (natDegree_mul_le_of_le hx h0.1),?_⟩
      rw [coeff_sub,coeff_mul_add_eq_of_natDegree_le hd h1.1,
        coeff_mul_add_eq_of_natDegree_le hx h0.1,coeff_C_mul,h1.2,h0.2]

end RKResearch.Certified.Graded.IntegralWord.CapLead
