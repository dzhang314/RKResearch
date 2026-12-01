module
public import ERK12RawEightTriplePrimitiveReads
public import ERK12RawEightTripleSelectors
public import ERK12QZeroFixedDeterminants
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.RawEightTriple

open QZeroSquare
noncomputable section

/-- Ordinary coefficient coordinates of a genuine quadratic read. -/
def evalQuad (p : Fin 3 → ℝ) (x : ℝ) : ℝ := p 0 + p 1*x + p 2*x^2

private theorem scaled_cross_reads
    {sa sb ka kb p q w : ℝ} (ha : ka= -w*p) (hb : kb= -w*q) :
    (kb*sa-ka*sb)*p=ka*(sa*q-sb*p) := by
  rw [ha,hb]
  ring

private theorem cancelled_quad (sa sb : ℝ) (p q : Fin 3 → ℝ)
    (lead : sa*q 2=sb*p 2) (x : ℝ) :
    sa*evalQuad q x-sb*evalQuad p x=(sa*q 0-sb*p 0)+(sa*q 1-sb*p 1)*x := by
  calc
    _=(sa*q 0-sb*p 0)+(sa*q 1-sb*p 1)*x+(sa*q 2-sb*p 2)*x^2 := by
      unfold evalQuad
      ring
    _=_ := by rw [lead,sub_self,zero_mul,add_zero]

private theorem cross_term_sum (z : Nat → ℝ) (a b d e f : Nat) (p : Fin 3 → ℝ) :
    (∑ n : Fin 3,crossTerm realOps z a b d e f n.val * p n)=
      (z e-z f)*rowCross realOps z a b d*
        (cPrim realOps (z e) (z a)*cPrim realOps (z f) (z a))*evalQuad p (z d) := by
  let C := (z e-z f)*rowCross realOps z a b d*
    (cPrim realOps (z e) (z a)*cPrim realOps (z f) (z a))
  have pt (j : Fin 3) :
      crossTerm realOps z a b d e f j.val * p j=C*((z d)^j.val*p j) := by
    change (z e-z f)*rowCross realOps z a b d*
      ((cPrim realOps (z e) (z a)*cPrim realOps (z f) (z a))*power realOps (z d) j.val)*p j=_
    rw [real_power_eq]
    unfold C
    ring
  simp_rw [pt]
  change (∑ j : Fin 3,C*((z d)^j.val*p j))=C*evalQuad p (z d)
  rw [←Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_three]
  change (z d)^0*p 0+(z d)^1*p 1+(z d)^2*p 2=evalQuad p (z d)
  unfold evalQuad
  ring

/-- A divided-difference row vanishes with the exact causal
reads and the shared leading-coefficient direction. No division
by a primitive, a signed mass, or a numerical clock is used. -/
theorem paid_triple_affine_row
    (z : Nat → ℝ) (a b d e f : Nat) (p q : Fin 3 → ℝ) (w : Nat → ℝ)
    (lead : jXD realOps (z a)*q 2=jXD realOps (z b)*p 2)
    (rA : ∀ j,j=d ∨ j=e ∨ j=f →
      cPrim realOps (z j) (z a)= -w j*evalQuad p (z j))
    (rB : ∀ j,j=d ∨ j=e ∨ j=f →
      cPrim realOps (z j) (z b)= -w j*evalQuad q (z j)) :
    (∑ n : Fin 3,affineRow realOps z a b d e f n.val*p n)=0 := by
  let sa := jXD realOps (z a)
  let sb := jXD realOps (z b)
  let k (j : Nat) := cPrim realOps (z j) (z a)
  let l := sa*q 0-sb*p 0
  let m := sa*q 1-sb*p 1
  have bind (j : Nat) (hit : j=d ∨ j=e ∨ j=f) :
      rowCross realOps z a b j*evalQuad p (z j)=k j*(l+m*z j) := by
    change (cPrim realOps (z j) (z b)*sa-k j*sb)*evalQuad p (z j)=k j*(l+m*z j)
    calc
      _=k j*(sa*evalQuad q (z j)-sb*evalQuad p (z j)) :=
        scaled_cross_reads (rA j hit) (rB j hit)
      _=_ := by rw [cancelled_quad sa sb p q lead]
  have sep (n : Fin 3) :
      affineRow realOps z a b d e f n.val*p n=
        crossTerm realOps z a b d e f n.val*p n+
        crossTerm realOps z a b e f d n.val*p n+
        crossTerm realOps z a b f d e n.val*p n := by
    change (crossTerm realOps z a b d e f n.val+
      crossTerm realOps z a b e f d n.val+
      crossTerm realOps z a b f d e n.val)*p n=_
    ring
  simp_rw [sep]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,cross_term_sum,cross_term_sum,cross_term_sum]
  change
    (z e-z f)*rowCross realOps z a b d*(k e*k f)*evalQuad p (z d)+
    (z f-z d)*rowCross realOps z a b e*(k f*k d)*evalQuad p (z e)+
    (z d-z e)*rowCross realOps z a b f*(k d*k e)*evalQuad p (z f)=0
  calc
    _=(z e-z f)*(k e*k f)*(rowCross realOps z a b d*evalQuad p (z d))+
      (z f-z d)*(k f*k d)*(rowCross realOps z a b e*evalQuad p (z e))+
      (z d-z e)*(k d*k e)*(rowCross realOps z a b f*evalQuad p (z f)) := by ring
    _=0 := by
      rw [bind d (Or.inl rfl),bind e (Or.inr (Or.inl rfl)),bind f (Or.inr (Or.inr rfl))]
      ring

/-- The fixed real table excludes three paid stages with the
actual omission pattern. Labels (a,b,c) here are numeric indices
only and need not be increasing in physical chronology. -/
theorem real_paid_three_stage_reads_false {z : Fin 5 → ℝ}
    (within : ∀ i,RealHolds (fineBox i.val) (z i)) (a b c : Fin 5)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (p q r : Fin 3 → ℝ) (w : Nat → ℝ)
    (p0 : p≠0)
    (leadB : jXD realOps (z a)*q 2=jXD realOps (z b)*p 2)
    (leadC : jXD realOps (z a)*r 2=jXD realOps (z c)*p 2)
    (readA : ∀ j : Fin 5,cPrim realOps (z j) (z a)= -w j.val*evalQuad p (z j))
    (readB : ∀ j : Fin 5,j≠a → cPrim realOps (z j) (z b)= -w j.val*evalQuad q (z j))
    (readC : ∀ j : Fin 5,j≠a → j≠b → cPrim realOps (z j) (z c)= -w j.val*evalQuad r (z j)) :
    False := by
  let Z := extendFive z
  have read0 (j : Nat) (lt : j<5) :
      cPrim realOps (Z j) (Z a.val)= -w j*evalQuad p (Z j) := by
    have t := readA (⟨j,lt⟩:Fin 5)
    rw [show Z j=z ⟨j,lt⟩ from extendFive_at z ⟨j,lt⟩,show Z a.val=z a from extendFive_at z a]
    exact t
  have read1 (j : Nat) (lt : j<5) (na : j≠a.val) :
      cPrim realOps (Z j) (Z b.val)= -w j*evalQuad q (Z j) := by
    have t := readB (⟨j,lt⟩:Fin 5) (fun same=>na (congrArg Fin.val same))
    rw [show Z j=z ⟨j,lt⟩ from extendFive_at z ⟨j,lt⟩,show Z b.val=z b from extendFive_at z b]
    exact t
  have read2 (j : Nat) (lt : j<5) (na : j≠a.val) (nb : j≠b.val) :
      cPrim realOps (Z j) (Z c.val)= -w j*evalQuad r (Z j) := by
    have t := readC (⟨j,lt⟩:Fin 5) (fun same=>na (congrArg Fin.val same))
      (fun same=>nb (congrArg Fin.val same))
    rw [show Z j=z ⟨j,lt⟩ from extendFive_at z ⟨j,lt⟩,show Z c.val=z c from extendFive_at z c]
    exact t
  have Lb : jXD realOps (Z a.val)*q 2=jXD realOps (Z b.val)*p 2 := by
    simpa only [Z,extendFive_at] using leadB
  have Lc : jXD realOps (Z a.val)*r 2=jXD realOps (Z c.val)*p 2 := by
    simpa only [Z,extendFive_at] using leadC
  have second (i : Fin 4) :
      (∑ j : Fin 3,affineRow realOps Z a.val b.val (omitOne a.val 0) (omitOne a.val 1)
        (omitOne a.val i.val) j.val*p j)=0 := by
    have guards (j : Nat)
        (hit : j=omitOne a.val 0 ∨ j=omitOne a.val 1 ∨ j=omitOne a.val i.val) :
        j<5 ∧ j≠a.val := by
      rcases hit with h|h|h
      · rw [h]; exact omit_one_guard a 0
      · rw [h]; exact omit_one_guard a 1
      · rw [h]; exact omit_one_guard a i
    exact paid_triple_affine_row Z a.val b.val _ _ _ p q w Lb
      (fun j hj=>read0 j (guards j hj).1)
      (fun j hj=>read1 j (guards j hj).1 (guards j hj).2)
  have third :
      (∑ j : Fin 3,affineRow realOps Z a.val c.val (omitTwo a.val b.val 0)
        (omitTwo a.val b.val 1) (omitTwo a.val b.val 2) j.val*p j)=0 := by
    have guards (j : Nat)
        (hit : j=omitTwo a.val b.val 0 ∨ j=omitTwo a.val b.val 1 ∨ j=omitTwo a.val b.val 2) :
        j<5 ∧ j≠a.val ∧ j≠b.val := by
      rcases hit with h|h|h
      · rw [h]; exact omit_two_guard a b ab 0
      · rw [h]; exact omit_two_guard a b ab 1
      · rw [h]; exact omit_two_guard a b ab 2
    exact paid_triple_affine_row Z a.val c.val _ _ _ p r w Lc
      (fun j hj=>read0 j (guards j hj).1)
      (fun j hj=>read2 j (guards j hj).1 (guards j hj).2.1 (guards j hj).2.2)
  have ker (i : Fin 3) : (∑ j : Fin 3,tripleMatrix realOps Z a.val b.val c.val i.val j.val*p j)=0 := by
    have h : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
    rcases h with h|h|h
    · rw [h]
      simpa only [tripleMatrix,Nat.zero_add,ite_eq_left (by decide : (0:Nat)<2)] using second ⟨2,by decide⟩
    · rw [h]
      simpa only [tripleMatrix,ite_eq_left (by decide : (1:Nat)<2),Nat.reduceAdd] using second ⟨3,by decide⟩
    · rw [h]
      simpa only [tripleMatrix,ite_eq_right (by decide : ¬(2:Nat)<2)] using third
  exact (triple_real_det_nonzero within a b c ab ac bc) (det3_zero_of_kernel p0 ker)

#print axioms paid_triple_affine_row
#print axioms real_paid_three_stage_reads_false

end
end RKResearch.Certified.Graded.ERK12.RawEightTriple
end
