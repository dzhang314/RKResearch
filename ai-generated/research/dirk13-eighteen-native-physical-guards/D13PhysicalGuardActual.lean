module

public import D13PhysicalIntervalSound

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Density

open D13RationalRoot D13RationalRoot.PhysicalIntervals Polynomial Set
open scoped Polynomial Matrix

noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem boundsCoeffs (x : V8) (hx : InRootBox x) :
    List.Forall₂ Box.bound densityCoeffBoxes
      [coeff (Xsite x) (physicalWeight x) 0,coeff (Xsite x) (physicalWeight x) 1,
       coeff (Xsite x) (physicalWeight x) 2,coeff (Xsite x) (physicalWeight x) 3,
       coeff (Xsite x) (physicalWeight x) 4] := by
  have R0 := gr693 x hx
  have R1 := gr697 x hx
  have R2 := gr701 x hx
  have R3 := gr705 x hx
  have R4 := gr709 x hx
  rw [coef_lit0,show gbox693=guardBox693 by decide +kernel] at R0
  rw [coef_lit1,show gbox697=guardBox697 by decide +kernel] at R1
  rw [coef_lit2,show gbox701=guardBox701 by decide +kernel] at R2
  rw [coef_lit3,show gbox705=guardBox705 by decide +kernel] at R3
  rw [coef_lit4,show gbox709=guardBox709 by decide +kernel] at R4
  exact .cons R0 (.cons R1 (.cons R2 (.cons R3 (.cons R4 .nil))))

def narrowPt (i : Fin 4) (u : Bool) : ℝ :=
  ((narrowNum i + if u then 1 else 0 : Int):ℝ) / (narrowDenom:ℝ)

private theorem narrowPt_bound (i : Fin 4) (u : Bool) : (rootEnd i u).bound (narrowPt i u) :=
  Box.bound_rat _ _ (by decide)

private theorem narrow_fence (x : V8) (hx : InRootBox x) (i : Fin 4) (u : Bool) :
    realSide (fenceSide i u) ((literalDensity x).eval (narrowPt i u)) := by
  have B := horner_bound (narrowPt_bound i u) (boundsCoeffs x hx)
  have S := side_sound (fences_ok i u) B
  rw [poly_horner] at S
  let a := coeff (Xsite x) (physicalWeight x)
  have E : literalDensity x=polyList [a 0,a 1,a 2,a 3,a 4] := by
    simp only [literalDensity,density,pOf,Fin.sum_univ_succ,Fin.sum_univ_zero,polyList]
    change C (a 0)*X^0+(C (a 1)*X^1+(C (a 2)*X^2+(C (a 3)*X^3+(C (a 4)*X^4+0))))=_
    ring
  rw [E]
  exact S

def TightDensityRoots (r : Fin 4→ℝ) : Prop :=
  ∀ i, narrowPt i false < r i ∧ r i < narrowPt i true

private theorem tight_windows_in_broad (i : Fin 4) :
    bracketLo i < narrowPt i false ∧ narrowPt i false < narrowPt i true ∧
      narrowPt i true < bracketHi i := by
  fin_cases i <;> norm_num [bracketLo,bracketHi,narrowPt,narrowNum,narrowDenom]

private theorem broad_disjoint {i j : Fin 4} (ij : i<j) : bracketHi i < bracketLo j := by
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; exact (by decide : ¬(_ < _)) ij) | norm_num [bracketHi,bracketLo]

private theorem density_cont (x : V8) : Continuous fun u : ℝ => (literalDensity x).eval u := by
  let a := coeff (Xsite x) (physicalWeight x)
  have f : (fun u : ℝ => (literalDensity x).eval u) =
      fun u => a 0+(a 1*u+(a 2*u^2+(a 3*u^3+a 4*u^4))) := by
    funext u
    norm_num [literalDensity,density,pOf,eval_finsetSum,eval_mul,eval_pow,Fin.sum_univ_succ,a]
  rw [f]
  exact continuous_const.add ((continuous_const.mul continuous_id).add
    ((continuous_const.mul (continuous_id.pow 2)).add
     ((continuous_const.mul (continuous_id.pow 3)).add (continuous_const.mul (continuous_id.pow 4)))))

private theorem strict_root (f : ℝ→ℝ) (ct : Continuous f) {a b : ℝ} (ab : a<b)
    (sg : f a<0 ∧ 0<f b ∨ 0<f a ∧ f b<0) :
    ∃ t, t∈Ioo a b ∧ f t=0 := by
  have br : 0∈f '' Icc a b := by
    rcases sg with s|s
    · exact intermediate_value_Icc ab.le ct.continuousOn ⟨s.1.le,s.2.le⟩
    · exact intermediate_value_Icc' ab.le ct.continuousOn ⟨s.2.le,s.1.le⟩
  obtain ⟨t,ht,eq⟩ := br
  have a0 : f a≠0 := by rcases sg with h|h; exact h.1.ne; exact h.1.ne'
  have b0 : f b≠0 := by rcases sg with h|h; exact h.2.ne'; exact h.2.ne
  exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun e=>a0 (e.symm ▸ eq)),
             lt_of_le_of_ne ht.2 (fun e=>b0 (e ▸ eq))⟩,eq⟩

/-- The same selected roots of the literal quartic, not a fresh
restriction on its four roots. The exact four-factor identity ensures
that each newly located narrow root is the old root in the same region. -/
theorem density_roots_tight (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : DensityRoots x r) : TightDensityRoots r := by
  intro i
  have split := density_splits x R
  have gn : (literalDensity x).coeff 4≠0 := (actual_density_lead_pos x hx).ne'
  have ss : (literalDensity x).eval (narrowPt i false)<0 ∧
      0<(literalDensity x).eval (narrowPt i true) ∨
      0<(literalDensity x).eval (narrowPt i false) ∧
      (literalDensity x).eval (narrowPt i true)<0 := by
    fin_cases i
    · exact Or.inr ⟨narrow_fence x hx 0 false,narrow_fence x hx 0 true⟩
    · exact Or.inl ⟨narrow_fence x hx 1 false,narrow_fence x hx 1 true⟩
    · exact Or.inr ⟨narrow_fence x hx 2 false,narrow_fence x hx 2 true⟩
    · exact Or.inl ⟨narrow_fence x hx 3 false,narrow_fence x hx 3 true⟩
  have q := tight_windows_in_broad i
  obtain ⟨u,hu,hz⟩ := strict_root _ (density_cont x) q.2.1 ss
  rw [split,eval_mul,eval_C] at hz
  have hr := (mul_eq_zero.mp hz).resolve_left gn
  rw [hull,Lagrange.eval_nodal,Finset.prod_eq_zero_iff] at hr
  obtain ⟨j,_,he⟩ := hr
  have eq : u=r j := sub_eq_zero.mp he
  have hj := (R j).1
  have ij : i=j := by
    rcases lt_trichotomy i j with a|a|a
    · have e := (hu.2.trans q.2.2).trans ((broad_disjoint a).trans hj.1)
      exact ((ne_of_lt e) eq).elim
    · exact a
    · have e := hj.2.trans ((broad_disjoint a).trans (q.1.trans hu.1))
      exact ((ne_of_lt e) eq.symm).elim
  simpa only [eq,←ij,Set.mem_Ioo] using hu

theorem rootWindow_bound {r : Fin 4→ℝ} (T : TightDensityRoots r) (i : Fin 4) :
    (rootWindow i).bound (r i) := by
  have lo := narrowPt_bound i false
  have hi := narrowPt_bound i true
  exact ⟨lo.1.trans (mul_le_mul_of_nonneg_right (T i).1.le Box.u_pos.le),
         (mul_le_mul_of_nonneg_right (T i).2.le Box.u_pos.le).trans hi.2⟩

theorem bound_zero : zeroB.bound 0 := by
  have s := Box.bound_rat 0 1 (by decide)
  simpa only [show Box.literal 0 1=zeroB by decide +kernel,Int.cast_zero,zero_div] using s

theorem bound_one : oneB.bound 1 := by
  have s := Box.bound_rat 1 1 (by decide)
  simpa only [show Box.literal 1 1=oneB by decide +kernel,Int.cast_one,Nat.cast_one,div_one] using s

theorem actualNodes_bound (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) (i : Fin 12) :
    (scalarBoxes i).bound (actualNodes x r i) := by
  fin_cases i
  · exact bound_zero
  · exact bound_one
  · change guardBox4.bound (Xsite x 0)
    rw [←site_lit0,show guardBox4=gbox4 by decide +kernel]
    exact gr4 x hx
  · change guardBox415.bound (Xsite x 1)
    rw [←site_lit1,show guardBox415=gbox415 by decide +kernel]
    exact gr415 x hx
  · change guardBox427.bound (Xsite x 2)
    rw [←site_lit2,show guardBox427=gbox427 by decide +kernel]
    exact gr427 x hx
  · change guardBox439.bound (Xsite x 3)
    rw [←site_lit3,show guardBox439=gbox439 by decide +kernel]
    exact gr439 x hx
  · change guardBox451.bound (Xsite x 4)
    rw [←site_lit4,show guardBox451=gbox451 by decide +kernel]
    exact gr451 x hx
  · change guardBox463.bound (Xsite x 5)
    rw [←site_lit5,show guardBox463=gbox463 by decide +kernel]
    exact gr463 x hx
  · exact rootWindow_bound R 0
  · exact rootWindow_bound R 1
  · exact rootWindow_bound R 2
  · exact rootWindow_bound R 3

theorem actualCofactor_bound (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) (i : Fin 12) :
    (cof boxOps scalarBoxes i).bound (cofactor (actualNodes x r) i) := by
  rw [←cof_real]
  exact mass_bound _ (coeffs_bound (map_bound (actualNodes_bound x hx R) _))

theorem actualDifference_bound (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) (i : Fin 12) :
    (diffProd boxOps scalarBoxes i).bound (difference (actualNodes x r) i) := by
  rw [←diff_real]
  have K : boxOps.q 1 0=oneB := by decide +kernel
  have Z : realOps.q 1 0=1 := by norm_num
  have B := map_bound (fun j=>sub_bound (actualNodes_bound x hx R i)
    (actualNodes_bound x hx R j)) (del i)
  have M : boxOps.mul=Box.mul := rfl
  have V : realOps.mul=((·*·) : ℝ→ℝ→ℝ) := rfl
  simpa only [diffProd,K,Z,M,V,List.prod_eq_foldr] using prod_bound B

theorem actual_cofactor_sign (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) (i : Fin 12) :
    realSide (cofSide i) (cofactor (actualNodes x r) i) :=
  side_sound (cofactors_ok i) (actualCofactor_bound x hx R i)

theorem actual_difference_sign (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) (i : Fin 12) :
    realSide (diffSide i) (difference (actualNodes x r) i) :=
  side_sound (differences_ok i) (actualDifference_bound x hx R i)

/-- All twelve individual signed weights are live. In scalar index
order the signs are -, +, +, -, +, -, -, +, +, +, +, +. -/
theorem actual_cardinal_sign (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) (i : Fin 12) :
    realSide (cofSide i == diffSide i) (cardWeight (actualNodes x r) i) := by
  have a := actual_cofactor_sign x hx R i
  have b := actual_difference_sign x hx R i
  rw [card_as_cofactor]
  cases hA : cofSide i <;> cases hB : diffSide i <;>
    simp only [hA,hB,realSide,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,BEq.beq] at *
  · exact div_pos_of_neg_of_neg a b
  · exact div_neg_of_neg_of_pos a b
  · exact div_neg_of_pos_of_neg a b
  · exact div_pos a b

theorem actual_cardinal_nonzero (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) (i : Fin 12) : cardWeight (actualNodes x r) i≠0 :=
  side_nonzero (actual_cardinal_sign x hx R i)

def oldCopyA (r : Fin 4→ℝ) : ℝ := 1-r 2
def oldCopyB (r : Fin 4→ℝ) : ℝ := 1-r 3
def firstNew (r : Fin 4→ℝ) : ℝ := 1-r 1

private theorem refl_bound {r : Fin 4→ℝ} (R : TightDensityRoots r) (i : Fin 4) :
    (rflCopy i).bound (1-r i) :=
  Box.bound_add bound_one (Box.bound_neg (rootWindow_bound R i))

theorem actual_a_nonzero {r : Fin 4→ℝ} (R : TightDensityRoots r) : oldCopyA r≠0 :=
  (Box.bound_inv (refl_bound R 2) ratio_inverse_ok).1

private theorem physical_ratio_bound {r : Fin 4→ℝ} (R : TightDensityRoots r) :
    ratioBox.bound (oldCopyB r/oldCopyA r) := by
  rw [div_eq_mul_inv]
  exact Box.bound_mul (refl_bound R 3) (Box.bound_inv (refl_bound R 2) ratio_inverse_ok).2

private theorem poles_bound {b : Box} {v : ℝ} (V : b.bound v) :
    List.Forall₂ Box.bound (poles boxOps b) (poles realOps v) := by
  let r2 := Box.bound_mul V V
  let p := q_bound
  exact .cons V (.cons (Box.bound_add V (p 1 0)) (.cons (sub_bound V (p 1 0))
    (.cons (sub_bound (Box.bound_mul (p 3 0) V) (p 2 0))
    (.cons (sub_bound (Box.bound_mul (p 16 0) V) (p 5 0))
    (.cons (Box.bound_add (sub_bound (Box.bound_mul (p 5 0) r2) (Box.bound_mul (p 5 0) V)) (p 1 0))
    (.cons (Box.bound_add (sub_bound (Box.bound_mul (p 32 0) r2) (Box.bound_mul (p 32 0) V)) (p 7 0)) .nil))))))

private theorem allApart {bs : List Box} {vs : List ℝ}
    (S : List.Forall₂ Box.bound bs vs) (ok : bs.all boxApart=true) :
    ∀ u ∈ vs, u≠0 := by
  induction S with
  | nil => simp
  | cons h _ ih =>
    simp only [List.all_cons,Bool.and_eq_true,List.mem_cons] at ok ⊢
    intro u hu
    rcases hu with rfl|hu
    · exact box_apart_ne ok.1 h
    · exact ih ok.2 u hu

theorem actual_old_poles {r : Fin 4→ℝ} (R : TightDensityRoots r) :
    ∀ u ∈ poles realOps (oldCopyB r/oldCopyA r), u≠0 :=
  allApart (poles_bound (physical_ratio_bound R)) poles_ok

def restoreSigma (a b c : ℝ) : ℝ :=
  2*(c*(c-a)*(c-b))*((c-a)*(c-b)+c*(c-a)+c*(c-b))

theorem actual_restore_denom {r : Fin 4→ℝ} (R : TightDensityRoots r) :
    0<restoreSigma (oldCopyA r) (oldCopyB r) (firstNew r) := by
  have A := refl_bound R 2
  have B := refl_bound R 3
  have C := refl_bound R 1
  let ca := sub_bound C A
  let cb := sub_bound C B
  let bb := Box.bound_mul (Box.bound_mul C ca) cb
  let db := Box.bound_add (Box.bound_add (Box.bound_mul ca cb) (Box.bound_mul C ca)) (Box.bound_mul C cb)
  have hgood : (sigma boxOps (rflCopy 2) (rflCopy 3) (rflCopy 1)).bound
      (sigma realOps (oldCopyA r) (oldCopyB r) (firstNew r)) :=
    Box.bound_mul (Box.bound_mul (q_bound 2 0) bb) db
  simpa [sigma,restoreSigma] using boxStrictPos restoration_ok hgood

theorem actual_shift_denom (x : V8) (hx : InRootBox x) : 0<h x-secondShift x := by
  have a := baseRange x hx 2 (by decide)
  have b := baseRange x hx 277 (by decide)
  rw [reflect2,show (logged 2).jb.x=guardBox2 by decide +kernel] at a
  rw [reflect277,show (logged 277).jb.x=guardBox277 by decide +kernel] at b
  have p : (guardBox2.sub guardBox277).bound (h x-secondShift x) :=
    Box.bound_add a (Box.bound_neg b)
  exact boxStrictPos shift_ok p

#print axioms density_roots_tight
#print axioms actual_cardinal_sign
#print axioms actual_cardinal_nonzero
#print axioms actual_old_poles
#print axioms actual_restore_denom
#print axioms actual_shift_denom

end
end RKResearch.Certified.Graded.DIRK13Density
