module
public import RKCert.ReviewedNative.FixedBallPreconditioner

@[expose] public section
namespace RKResearch.Certified.RationalBallSecant
open Expr
open scoped Matrix BigOperators
variable {n : ℕ}

namespace Expr.FixedJet
def add (a b : FixedJet n) : FixedJet n :=
  ⟨a.value.add b.value,Vector.zipWith FixedBall.add a.slopes b.slopes⟩
def neg (a : FixedJet n) : FixedJet n :=
  ⟨a.value.neg,a.slopes.map FixedBall.neg⟩
def mul (a b : FixedJet n) : FixedJet n :=
  ⟨a.value.mul b.value,Vector.zipWith (fun da db=>
    (a.value.mul db).add (da.mul b.value)) a.slopes b.slopes⟩
def sumJets (m : ℕ) (f : Fin m→FixedJet n) : FixedJet n :=
  match m with
  | 0 => ⟨FixedBall.point 0,Vector.ofFn fun _=>FixedBall.point 0⟩
  | m+1 => add (f 0) (sumJets m fun i=>f i.succ)

theorem jet_sumExpr (box : Fin n→FixedBall) (m : ℕ) (f : Fin m→Expr n) :
    fixedJet box (sumExpr m f) = sumJets m (fun i=>fixedJet box (f i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumExpr,fixedJet,sumJets,←ih,add]

end Expr.FixedJet

/-- Cache the residual jets once, then combine them with the rational
preconditioner. This avoids evaluating each rooted-tree polynomial
again for every output coordinate. -/
def fixedNewtonTable (F : Fin n→Expr n) (Q : Matrix (Fin n) (Fin n) ℚ)
    (box : Fin n→FixedBall) : Vector (FixedJet n) n :=
  let J := Vector.ofFn (fun i=>fixedJet box (F i))
  Vector.ofFn fun i =>
    FixedJet.add (fixedJet box (.var i))
      (FixedJet.neg (FixedJet.sumJets n fun j=>
        FixedJet.mul (fixedJet box (.const (Q i j))) J[j.val]))

theorem fixedNewtonTable_getElem (F : Fin n→Expr n) (Q : Matrix (Fin n) (Fin n) ℚ)
    (box : Fin n→FixedBall) (i : Fin n) :
    (fixedNewtonTable F Q box)[i.val]=fixedJet box (newton F Q i) := by
  simp only [fixedNewtonTable,Vector.getElem_ofFn,newton,fixedJet,FixedJet.jet_sumExpr,
    FixedJet.add,FixedJet.neg,FixedJet.mul]

def slopeTable (F : Fin n→Expr n) (Q : Matrix (Fin n) (Fin n) ℚ)
    (c : Fin n→ℚ) (r : ℚ) : Vector ℚ n :=
  let J := fixedNewtonTable F Q (fixedBox c r)
  J.map fun a=>∑ j : Fin n,a.slopes[j.val].mag

def correctionTable (F : Fin n→Expr n) (Q : Matrix (Fin n) (Fin n) ℚ)
    (c : Fin n→ℚ) : Vector ℚ n :=
  let J := fixedNewtonTable F Q (fixedBox c 0)
  Vector.ofFn fun i=>(J[i.val].value.add (FixedBall.point (-c i))).mag

theorem slopeTable_getElem (F : Fin n→Expr n) (Q : Matrix (Fin n) (Fin n) ℚ)
    (c : Fin n→ℚ) (r : ℚ) (i : Fin n) :
    (slopeTable F Q c r)[i.val]=fixedRowMag c r (newton F Q i) := by
  simp [slopeTable,Vector.getElem_map,fixedNewtonTable_getElem,fixedRowMag]

theorem correctionTable_getElem (F : Fin n→Expr n) (Q : Matrix (Fin n) (Fin n) ℚ)
    (c : Fin n→ℚ) (i : Fin n) :
    (correctionTable F Q c)[i.val]=fixedCorrection c (newton F Q i) i := by
  simp [correctionTable,Vector.getElem_ofFn,fixedNewtonTable_getElem,fixedCorrection]

def checkSlope (F : Fin n→Expr n) (Q : Matrix (Fin n) (Fin n) ℚ)
    (c : Fin n→ℚ) (r q : ℚ) : Bool :=
  (slopeTable F Q c r).toArray.all (fun a=>decide (a≤q))
def checkCorrection (F : Fin n→Expr n) (Q : Matrix (Fin n) (Fin n) ℚ)
    (c : Fin n→ℚ) (d : ℚ) : Bool :=
  (correctionTable F Q c).toArray.all (fun a=>decide (a≤d))

theorem checkSlope_sound (F : Fin n→Expr n) (Q : Matrix (Fin n) (Fin n) ℚ)
    (c : Fin n→ℚ) (r q : ℚ) (h : checkSlope F Q c r q=true) :
    ∀ i,fixedRowMag c r (newton F Q i)≤q := by
  intro i
  have hh := (Array.all_eq_true.mp h) i.val (by simpa using i.isLt)
  simpa [Vector.getElem_toArray,slopeTable_getElem] using hh

theorem checkCorrection_sound (F : Fin n→Expr n) (Q : Matrix (Fin n) (Fin n) ℚ)
    (c : Fin n→ℚ) (d : ℚ) (h : checkCorrection F Q c d=true) :
    ∀ i,fixedCorrection c (newton F Q i) i≤d := by
  intro i
  have hh := (Array.all_eq_true.mp h) i.val (by simpa using i.isLt)
  simpa [Vector.getElem_toArray,correctionTable_getElem] using hh

theorem exists_root_of_fixedChecks (F : Fin n→Expr n)
    (Q : Matrix (Fin n) (Fin n) ℚ) (c : Fin n→ℚ) (r q d : ℚ)
    (hr : 0≤r) (hq : 0≤q) (hq1 : q<1) (hd : 0≤d)
    (hbudget : d+q*r≤r)
    (hcenter : checkCorrection F Q c d=true) (hb : checkSlope F Q c r q=true) :
    ∃ x : Fin n→ℝ, (∀ i,(uniformBox c r i).Contains (x i)) ∧ evalMap F x=0 :=
  exists_root_of_fixedBall_no_inverse F Q c r q d hr hq hq1 hd hbudget
    (checkCorrection_sound F Q c d hcenter) (checkSlope_sound F Q c r q hb)

end RKResearch.Certified.RationalBallSecant
