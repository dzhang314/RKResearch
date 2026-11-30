module

public import D13PhysicalGuardActual
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace D13RationalRoot.PhysicalIntervals

open scoped BigOperators

noncomputable section

/-- A checked Gaussian pivot chain produces a real solution for every
right-hand side, using the same Schur complement in boxes and in the
real field. No determinant test or unstated inverse is used. -/
theorem solve_from_pivots {n : Nat} (B : Fin n→Fin n→Box)
    (A : Fin n→Fin n→ℝ) (AB : ∀ i j,(B i j).bound (A i j))
    (ok : pivotCheck B=true) (v : Fin n→ℝ) :
    ∃ u : Fin n→ℝ, ∀ i, (∑ j : Fin n,A i j*u j)=v i := by
  induction n with
  | zero => exact ⟨fun i=>i.elim0,fun i=>i.elim0⟩
  | succ n ih =>
    simp only [pivotCheck] at ok
    generalize eq : (B 0 0).inv?=iv at ok
    cases iv with
    | none => contradiction
    | some ib =>
      have bv := Box.bound_inv (AB 0 0) eq
      let pi := (A 0 0)⁻¹
      let B' := schur boxOps ib B
      let A' := schur realOps pi A
      let v' : Fin n→ℝ := fun i=>v i.succ-A i.succ 0*pi*v 0
      have bound' (i j : Fin n) : (B' i j).bound (A' i j) :=
        sub_bound (AB i.succ j.succ)
          (Box.bound_mul (Box.bound_mul (AB i.succ 0) bv.2) (AB 0 j.succ))
      obtain ⟨u,hu⟩ := ih B' A' bound' ok v'
      let p := ∑ j : Fin n, A 0 j.succ*u j
      let u0 := (v 0-p)*pi
      refine ⟨Fin.cases u0 u,?_⟩
      intro i
      refine Fin.cases (motive:=fun i=>(∑ j : Fin (n+1),A i j*Fin.cases u0 u j)=v i)
        ?_ (fun l=>?_) i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero,Fin.cases_succ]
        change A 0 0 * ((v 0-p)*(A 0 0)⁻¹)+p=v 0
        field_simp [bv.1]; ring
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero,Fin.cases_succ]
        let g := ∑ j : Fin n, A l.succ j.succ*u j
        have e : (∑ j : Fin n,A' l j*u j)=g-A l.succ 0*pi*p := by
          simp only [A',g,p,schur,realSub,realMul,sub_mul,Finset.sum_sub_distrib,
            Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring
        have h := hu l
        rw [e] at h
        change g-A l.succ 0*pi*p=v l.succ-A l.succ 0*pi*v 0 at h
        change A l.succ 0*((v 0-p)*pi)+g=v l.succ
        linear_combination h

theorem powers_bound {b : Box} {x : ℝ} (hx : b.bound x) (j : Nat) :
    (powers boxOps b j).bound (powers realOps x j) := by
  induction j with
  | zero => exact q_bound 1 0
  | succ j ih => exact Box.bound_mul hx ih

theorem powers_real (a : ℝ) (k : Nat) : powers realOps a k=a^k := by
  induction k with
  | zero => norm_num [powers]
  | succ j ih => simp only [powers,realMul,ih,pow_succ']

theorem feature_bound {y g h : Box} {Y G H : ℝ}
    (hy : y.bound Y) (hg : g.bound G) (hh : h.bound H) (i : Nat) :
    (feature boxOps y g h i).bound (feature realOps Y G H i) := by
  unfold feature
  split_ifs <;> first | exact powers_bound hy i | exact hg | exact hh | exact Box.bound_mul hy hh

theorem feature_real (y g h : ℝ) (i : Nat) :
    feature realOps y g h i =
      if i<6 then y^i else if i=6 then g else if i=7 then h else y*h := by
  simp only [feature,powers_real,realMul]

end
end D13RationalRoot.PhysicalIntervals

namespace RKResearch.Certified.Graded.DIRK13Density

open D13RationalRoot D13RationalRoot.PhysicalIntervals Polynomial
open scoped Polynomial Matrix BigOperators
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def newSlot : Fin 10→Fin 12 := ![0,2,3,2,4,5,6,7,8,9]
def newX (x : V8) (r : Fin 4→ℝ) (i : Fin 10) : ℝ := actualNodes x r (newSlot i)
def newWeight (x : V8) (r : Fin 4→ℝ) (i : Fin 10) : ℝ :=
  if i.val=1 ∨ i.val=3 then cardWeight (actualNodes x r) (newSlot i)/2
  else cardWeight (actualNodes x r) (newSlot i)

theorem newWeight_live (x : V8) (r : Fin 4→ℝ) (hx : InRootBox x)
    (R : TightDensityRoots r) (i : Fin 10) : newWeight x r i≠0 := by
  unfold newWeight
  split_ifs
  · exact div_ne_zero (actual_cardinal_nonzero x hx R _) (by norm_num)
  · exact actual_cardinal_nonzero x hx R _

def newHead (x : V8) (r : Fin 4→ℝ) (i : Fin 4) : ℝ :=
  -((((s x)^4 * ((literalDensity x).coeff 4)⁻¹)*r i) *
    (cofactor (actualNodes x r) (Fin.natAdd 8 i))⁻¹)

def newY (x : V8) (r : Fin 4→ℝ) : Fin 10→ℝ :=
  ![0,1,7/5,1,14/11,-3/10,v x,w x,r 0*(s x)⁻¹,r 1*(s x)⁻¹]
def newG : Fin 10→ℝ := ![0,1/6,0,-1/6,0,0,0,0,0,0]
def newH (x : V8) (r : Fin 4→ℝ) : Fin 10→ℝ :=
  ![0,0,343/1800,5/12,8575/43923,k x,fifthAmp x,h x,newHead x r 0,newHead x r 1]

theorem newScale_ne (x : V8) (hx : InRootBox x) : s x≠0 :=
  (Box.bound_inv (gr4 x hx) (by simpa only [show gbox4=guardBox4 by decide +kernel] using invS_ok)).1

theorem newX_scale (x : V8) (r : Fin 4→ℝ) (sx : s x≠0) (i : Fin 10) :
    newX x r i=s x*newY x r i := by
  fin_cases i
  · change (0:ℝ)=s x*0
    simp
  · change s x*((1:ℝ)/1)=s x*1
    norm_num
  · rfl
  · change s x*((1:ℝ)/1)=s x*1
    norm_num
  · rfl
  · rfl
  · rfl
  · rfl
  · change r 0=s x*(r 0*(s x)⁻¹)
    field_simp
  · change r 1=s x*(r 1*(s x)⁻¹)
    field_simp

private theorem guarded1 (x : V8) (hx : InRootBox x) : guardBox1.bound (v x) := by
  have a := baseRange x hx 1 (by decide)
  rw [reflect1,show (logged 1).jb.x=guardBox1 by decide +kernel] at a
  exact a

private theorem guarded3 (x : V8) (hx : InRootBox x) : guardBox3.bound (w x) := by
  have a := baseRange x hx 3 (by decide)
  rw [reflect3,show (logged 3).jb.x=guardBox3 by decide +kernel] at a
  exact a

private theorem guardedScale (x : V8) (hx : InRootBox x) : guardBox4.bound (s x) := by
  have a := gr4 x hx
  rw [show gbox4=guardBox4 by decide +kernel] at a
  exact a

private theorem guardedGamma (x : V8) (hx : InRootBox x) :
    guardBox709.bound ((literalDensity x).coeff 4) := by
  have a := gr709 x hx
  rw [coef_lit4,←density_coeff4,show gbox709=guardBox709 by decide +kernel] at a
  exact a

private theorem input_literal (a : Int) {d : Nat} (hd : 0<d) :
    (Box.literal a d).bound ((a:ℝ)/(d:ℝ)) :=
  Box.bound_rat a d hd

private theorem tapY_bound (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) (j : Fin 9) : (tapClock j).bound (newY x r j.castSucc) := by
  fin_cases j
  · exact bound_zero
  · exact bound_one
  · change (Box.literal 7 5).bound ((7:ℝ)/5)
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using input_literal 7 (d:=5) (by decide)
  · exact bound_one
  · change (Box.literal 14 11).bound ((14:ℝ)/11)
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using input_literal 14 (d:=11) (by decide)
  · change (Box.literal (-3) 10).bound (((-3):ℝ)/10)
    simpa only [Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat] using input_literal (-3) (d:=10) (by decide)
  · exact guarded1 x hx
  · exact guarded3 x hx
  · exact Box.bound_mul (rootWindow_bound R 0) (Box.bound_inv (guardedScale x hx) invS_ok).2

private theorem tapG_bound (j : Fin 9) : (tapG j).bound (newG j.castSucc) := by
  fin_cases j
  · exact bound_zero
  · change (Box.literal 1 6).bound ((1:ℝ)/6)
    simpa only [Int.cast_one,Nat.cast_ofNat] using input_literal 1 (d:=6) (by decide)
  · exact bound_zero
  · change (Box.literal (-1) 6).bound (((-1):ℝ)/6)
    simpa only [Int.cast_neg,Int.cast_one,Nat.cast_ofNat] using input_literal (-1) (d:=6) (by decide)
  · exact bound_zero
  · exact bound_zero
  · exact bound_zero
  · exact bound_zero
  · exact bound_zero

private theorem guarded0 (x : V8) (hx : InRootBox x) : guardBox0.bound (k x) := by
  have a := baseRange x hx 0 (by decide)
  rw [reflect0,show (logged 0).jb.x=guardBox0 by decide +kernel] at a
  exact a

private theorem guardedAmp (x : V8) (hx : InRootBox x) : guardBox126.bound (fifthAmp x) := by
  have a := baseRange x hx 126 (by decide)
  rw [reflect126,show (logged 126).jb.x=guardBox126 by decide +kernel] at a
  exact a

private theorem guardedH (x : V8) (hx : InRootBox x) : guardBox2.bound (h x) := by
  have a := baseRange x hx 2 (by decide)
  rw [reflect2,show (logged 2).jb.x=guardBox2 by decide +kernel] at a
  exact a

private theorem head_bound (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) :
    (newHeadBox 0 invCofA).bound (newHead x r 0) := by
  have S := powers_bound (guardedScale x hx) 4
  rw [powers_real] at S
  have Ga := (Box.bound_inv (guardedGamma x hx) invGamma_ok).2
  have Mc := (Box.bound_inv (actualCofactor_bound x hx R 8) invCofA_ok).2
  exact Box.bound_neg (Box.bound_mul (Box.bound_mul (Box.bound_mul S Ga) (rootWindow_bound R 0)) Mc)

private theorem tapH_bound (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) (j : Fin 9) : (tapH j).bound (newH x r j.castSucc) := by
  fin_cases j
  · exact bound_zero
  · exact bound_zero
  · change (Box.literal 343 1800).bound ((343:ℝ)/1800)
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using input_literal 343 (d:=1800) (by decide)
  · change (Box.literal 5 12).bound ((5:ℝ)/12)
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using input_literal 5 (d:=12) (by decide)
  · change (Box.literal 8575 43923).bound ((8575:ℝ)/43923)
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using input_literal 8575 (d:=43923) (by decide)
  · exact guarded0 x hx
  · exact guardedAmp x hx
  · exact guardedH x hx
  · exact head_bound x hx R

def actualFeature (x : V8) (r : Fin 4→ℝ) (m : Nat) (j : Fin 10) : ℝ :=
  feature realOps (newY x r j) (newG j) (newH x r j) m

private theorem swapInvol (m : Nat) : swap36 (swap36 m)=m := by
  unfold swap36
  by_cases a : m=3
  · simp [a]
  · by_cases b : m=6
    · simp [b]
    · simp [a,b]

private theorem swapInBounds {n : Nat} (hn : 7≤n) (i : Fin n) : swap36 i.val<n := by
  unfold swap36
  split_ifs <;> omega

private theorem native_taps (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) {n : Nat} (lo : 7≤n) (hi : n≤9)
    (ok : pivotCheck (tapBoxes hi)=true) (v : Fin n→ℝ) :
    ∃ u : Fin n→ℝ, ∀ i : Fin n,
      (∑ j : Fin n, actualFeature x r i.val (j.castLE (hi.trans (by decide)))*u j)=v i := by
  let y : Fin 9→ℝ := fun j=>newY x r j.castSucc
  let g : Fin 9→ℝ := fun j=>newG j.castSucc
  let h : Fin 9→ℝ := fun j=>newH x r j.castSucc
  let pi : Fin n→Fin n := fun i=>⟨swap36 i.val,swapInBounds lo i⟩
  have pi2 (i : Fin n) : pi (pi i)=i := Fin.ext (swapInvol i.val)
  have lookup (i j : Fin n) : (tapBoxes hi i j).bound (causalMatrix realOps y g h hi i j) :=
    feature_bound (tapY_bound x hx R _) (tapG_bound _) (tapH_bound x hx R _) _
  obtain ⟨u,hu⟩ := solve_from_pivots (tapBoxes hi) (causalMatrix realOps y g h hi) lookup ok (v ∘ pi)
  refine ⟨u,fun i=>?_⟩
  have e := hu (pi i)
  simp only [Function.comp_apply,pi2] at e
  have ee : ∀ j : Fin n, causalMatrix realOps y g h hi (pi i) j =
      actualFeature x r i.val (j.castLE (hi.trans (by decide))) := by
    intro j
    change feature realOps _ _ _ (swap36 (swap36 i.val)) = _
    rw [swapInvol]
    rfl
  simpa only [ee] using e

/-- Guarded real causal 7-tap solve on the actual normalized feature list. -/
theorem actual_taps7 (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) (v : Fin 7→ℝ) :
    ∃ u : Fin 7→ℝ, ∀ i : Fin 7,
      (∑ j : Fin 7, actualFeature x r i.val (j.castLE (by decide))*u j)=v i :=
  native_taps x hx R (by decide) (by decide) tap7_ok v

/-- Guarded real causal 8-tap solve on the actual normalized feature list. -/
theorem actual_taps8 (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) (v : Fin 8→ℝ) :
    ∃ u : Fin 8→ℝ, ∀ i : Fin 8,
      (∑ j : Fin 8, actualFeature x r i.val (j.castLE (by decide))*u j)=v i :=
  native_taps x hx R (by decide) (by decide) tap8_ok v

/-- Guarded real causal 9-tap solve on the actual normalized feature list. -/
theorem actual_taps9 (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) (v : Fin 9→ℝ) :
    ∃ u : Fin 9→ℝ, ∀ i : Fin 9,
      (∑ j : Fin 9, actualFeature x r i.val (j.castLE (by decide))*u j)=v i :=
  native_taps x hx R (by decide) (by decide) tap9_ok v

#print axioms actual_taps7
#print axioms actual_taps8
#print axioms actual_taps9

end
end RKResearch.Certified.Graded.DIRK13Density
