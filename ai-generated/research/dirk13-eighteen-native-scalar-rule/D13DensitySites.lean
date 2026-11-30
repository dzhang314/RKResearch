module

public import D13DensityFence
public import D13DensityNodal
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Density

open D13RationalRoot Polynomial Set
open scoped Polynomial Matrix

noncomputable section

def bracketLo : Fin 4→ℝ := ![19/100,9/20,7/10,9/10]
def bracketHi : Fin 4→ℝ := ![21/100,49/100,3/4,47/50]

def literalDensity (x : V8) : P := density (Xsite x) (physicalWeight x)

private theorem density_continuous (x : V8) : Continuous fun u : ℝ => (literalDensity x).eval u := by
  let a := coeff (Xsite x) (physicalWeight x)
  have f : (fun u : ℝ => (literalDensity x).eval u)=
      fun u => a 0+(a 1*u+(a 2*u^2+(a 3*u^3+a 4*u^4))) := by
    funext u
    norm_num [literalDensity,density,pOf,eval_finsetSum,eval_mul,eval_pow,Fin.sum_univ_succ,a]
  rw [f]
  exact continuous_const.add ((continuous_const.mul continuous_id).add
    ((continuous_const.mul (continuous_id.pow 2)).add
     ((continuous_const.mul (continuous_id.pow 3)).add (continuous_const.mul (continuous_id.pow 4)))))

private theorem strictIVT (f : ℝ→ℝ) (ct : Continuous f) {a b : ℝ} (ab : a < b)
    (sign : f a < 0 ∧ 0 < f b ∨ 0 < f a ∧ f b < 0) :
    ∃ r, r∈Ioo a b ∧ f r=0 := by
  have he : 0∈f '' Icc a b := by
    rcases sign with s|s
    · exact intermediate_value_Icc ab.le ct.continuousOn ⟨s.1.le,s.2.le⟩
    · exact intermediate_value_Icc' ab.le ct.continuousOn ⟨s.2.le,s.1.le⟩
  obtain ⟨r,hr,z⟩ := he
  have a0 : f a≠0 := by rcases sign with h|h; exact h.1.ne; exact h.1.ne'
  have b0 : f b≠0 := by rcases sign with h|h; exact h.2.ne'; exact h.2.ne
  exact ⟨r,⟨lt_of_le_of_ne hr.1 (fun e=>a0 (e.symm ▸ z)),
             lt_of_le_of_ne hr.2 (fun e=>b0 (e ▸ z))⟩,z⟩

def DensityRoots (x : V8) (r : Fin 4→ℝ) : Prop :=
  ∀ i, r i ∈ Ioo (bracketLo i) (bracketHi i) ∧ (literalDensity x).eval (r i)=0

theorem four_real_density_roots (x : V8) (hx : InRootBox x) : ∃ r, DensityRoots x r := by
  have existsEach (i : Fin 4) :
      ∃ r : ℝ, r∈Ioo (bracketLo i) (bracketHi i) ∧ (literalDensity x).eval r=0 := by
    apply strictIVT _ (density_continuous x)
    · fin_cases i <;> norm_num [bracketLo,bracketHi]
    · fin_cases i
      · exact Or.inr ⟨fence_bound0 x hx,fence_bound1 x hx⟩
      · exact Or.inl ⟨fence_bound2 x hx,fence_bound3 x hx⟩
      · exact Or.inr ⟨fence_bound4 x hx,fence_bound5 x hx⟩
      · exact Or.inl ⟨fence_bound6 x hx,fence_bound7 x hx⟩
  choose r h using existsEach
  exact ⟨r,h⟩

private theorem distinctRoots {x : V8} {r : Fin 4→ℝ} (R : DensityRoots x r) :
    Function.Injective r := by
  intro i j eq
  have a := (R i).1
  have b := (R j).1
  fin_cases i <;> fin_cases j
  · rfl
  · change r 0=r 1 at eq
    exfalso
    norm_num [bracketLo,bracketHi,Set.mem_Ioo] at a b
    linarith only [a.1,a.2,b.1,b.2,eq]
  · change r 0=r 2 at eq
    exfalso
    norm_num [bracketLo,bracketHi,Set.mem_Ioo] at a b
    linarith only [a.1,a.2,b.1,b.2,eq]
  · change r 0=r 3 at eq
    exfalso
    norm_num [bracketLo,bracketHi,Set.mem_Ioo] at a b
    linarith only [a.1,a.2,b.1,b.2,eq]
  · change r 1=r 0 at eq
    exfalso
    norm_num [bracketLo,bracketHi,Set.mem_Ioo] at a b
    linarith only [a.1,a.2,b.1,b.2,eq]
  · rfl
  · change r 1=r 2 at eq
    exfalso
    norm_num [bracketLo,bracketHi,Set.mem_Ioo] at a b
    linarith only [a.1,a.2,b.1,b.2,eq]
  · change r 1=r 3 at eq
    exfalso
    norm_num [bracketLo,bracketHi,Set.mem_Ioo] at a b
    linarith only [a.1,a.2,b.1,b.2,eq]
  · change r 2=r 0 at eq
    exfalso
    norm_num [bracketLo,bracketHi,Set.mem_Ioo] at a b
    linarith only [a.1,a.2,b.1,b.2,eq]
  · change r 2=r 1 at eq
    exfalso
    norm_num [bracketLo,bracketHi,Set.mem_Ioo] at a b
    linarith only [a.1,a.2,b.1,b.2,eq]
  · rfl
  · change r 2=r 3 at eq
    exfalso
    norm_num [bracketLo,bracketHi,Set.mem_Ioo] at a b
    linarith only [a.1,a.2,b.1,b.2,eq]
  · change r 3=r 0 at eq
    exfalso
    norm_num [bracketLo,bracketHi,Set.mem_Ioo] at a b
    linarith only [a.1,a.2,b.1,b.2,eq]
  · change r 3=r 1 at eq
    exfalso
    norm_num [bracketLo,bracketHi,Set.mem_Ioo] at a b
    linarith only [a.1,a.2,b.1,b.2,eq]
  · change r 3=r 2 at eq
    exfalso
    norm_num [bracketLo,bracketHi,Set.mem_Ioo] at a b
    linarith only [a.1,a.2,b.1,b.2,eq]
  · rfl

private theorem RootBounds {x : V8} {r : Fin 4→ℝ} (R : DensityRoots x r) (i : Fin 4) :
    (19:ℝ)/100 < r i ∧ r i < 1 := by
  have z := (R i).1
  fin_cases i
  · change (19:ℝ)/100 < r 0 ∧ r 0 < 1
    norm_num [Set.mem_Ioo,bracketLo,bracketHi] at z
    constructor <;> linarith only [z.1,z.2]
  · change (19:ℝ)/100 < r 1 ∧ r 1 < 1
    norm_num [Set.mem_Ioo,bracketLo,bracketHi] at z
    constructor <;> linarith only [z.1,z.2]
  · change (19:ℝ)/100 < r 2 ∧ r 2 < 1
    norm_num [Set.mem_Ioo,bracketLo,bracketHi] at z
    constructor <;> linarith only [z.1,z.2]
  · change (19:ℝ)/100 < r 3 ∧ r 3 < 1
    norm_num [Set.mem_Ioo,bracketLo,bracketHi] at z
    constructor <;> linarith only [z.1,z.2]

theorem density_splits (x : V8) {r : Fin 4→ℝ} (R : DensityRoots x r) :
    literalDensity x=C ((literalDensity x).coeff 4)*hull r := by
  let D := literalDensity x
  let g := D.coeff 4
  let Q := C g*hull r
  have dD : D.natDegree≤4 := density_degree _ _
  have dQ : Q.natDegree≤4 := (natDegree_C_mul_le _ _).trans (hull_degree r).le
  have delta4 : (hull r).coeff 4=1 := by
    calc _=(hull r).coeff (hull r).natDegree := by rw [hull_degree]
         _=1 := hull_monic r
  have top : (D-Q).coeff 4=0 := by rw [coeff_sub,show Q=C g*hull r from rfl,coeff_C_mul,delta4,mul_one]; exact sub_self _
  have qd : (D-Q).natDegree≤3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases e : j=4
    · rw [e,top]
    · exact coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le_of_le dD dQ).trans_lt
        (by simpa only [max_self] using (show 4<j by omega)))
  classical
  let A : Finset ℝ := Finset.univ.image r
  have cn : A.card=4 := by simp [A,Finset.card_image_of_injective _ (distinctRoots R)]
  apply eq_of_degree_sub_lt_of_eval_finset_eq A
  · rw [cn]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le qd)
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    rw [(R i).2]
    simp [Q,hull_at_site r i]

private def endpoints : Fin 2→ℝ := ![0,1]

def actualNodes (x : V8) (r : Fin 4→ℝ) : Fin 12→ℝ :=
  Fin.append (Fin.append endpoints (Xsite x)) r

private theorem append_injective {p q : ℕ} {a : Fin p→ℝ} {b : Fin q→ℝ}
    (na : Function.Injective a) (nb : Function.Injective b) (dis : ∀ i j, a i≠b j) :
    Function.Injective (Fin.append a b) := by
  intro i j
  refine Fin.addCases (motive:=fun i=>Fin.append a b i=Fin.append a b j → i=j) ?_ ?_ i
  · intro u
    refine Fin.addCases (motive:=fun j=>Fin.append a b (Fin.castAdd q u)=Fin.append a b j→_ =j) ?_ ?_ j
    · intro v hv
      simp only [Fin.append_left] at hv
      rw [na hv]
    · intro v hv
      simp only [Fin.append_left,Fin.append_right] at hv
      exact ((dis u v) hv).elim
  · intro u
    refine Fin.addCases (motive:=fun j=>Fin.append a b (Fin.natAdd p u)=Fin.append a b j→_ =j) ?_ ?_ j
    · intro v hv
      simp only [Fin.append_left,Fin.append_right] at hv
      exact ((dis v u) hv.symm).elim
    · intro v hv
      simp only [Fin.append_right] at hv
      rw [nb hv]

theorem actual_nodes_distinct (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : DensityRoots x r) : Function.Injective (actualNodes x r) := by
  have e : Function.Injective endpoints := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [endpoints] at h
  have ex : ∀ i j,endpoints i≠Xsite x j := by
    intro i j
    fin_cases i
    · exact (prescribedNonzero x hx j).symm
    · exact (ne_of_lt ((prescribedSmall x hx j).trans (by norm_num : (19:ℝ)/100 < 1))).symm
  apply append_injective (append_injective e (prescribedDistinct x hx) ex) (distinctRoots R)
  intro i j
  have b := RootBounds R j
  refine Fin.addCases (motive:=fun i=>Fin.append endpoints (Xsite x) i≠r j) ?_ ?_ i
  · intro k
    rw [Fin.append_left]
    fin_cases k
    · exact ne_of_lt ((by norm_num : (0:ℝ)<19/100).trans b.1)
    · exact ne_of_gt b.2
  · intro k
    rw [Fin.append_right]
    exact ne_of_lt ((prescribedSmall x hx k).trans b.1)

private theorem hull_append {p q : ℕ} (a : Fin p→ℝ) (b : Fin q→ℝ) :
    hull (Fin.append a b)=hull a*hull b := by
  simp only [hull,Lagrange.nodal_eq]
  rw [Fin.prod_univ_add (a:=p) (b:=q)]
  simp only [Fin.append_left,Fin.append_right]

theorem actual_hull_factor (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ} (R : DensityRoots x r) :
    hull (actualNodes x r)=C ((literalDensity x).coeff 4)⁻¹*
      (X*(X-1)*hull (Xsite x)*literalDensity x) := by
  let g := (literalDensity x).coeff 4
  have gn : g≠0 := (actual_density_lead_pos x hx).ne'
  have H : hull endpoints=X*(X-1) := by
    simp only [hull,Lagrange.nodal_eq,Fin.prod_univ_succ,Fin.prod_univ_zero,endpoints]
    norm_num
  rw [actualNodes,hull_append,hull_append,H]
  calc
    _= C (g⁻¹*g)*(X*(X-1)*hull (Xsite x)*hull r) := by rw [inv_mul_cancel₀ gn,map_one,one_mul]
    _= C g⁻¹*(X*(X-1)*hull (Xsite x)*(C g*hull r)) := by rw [map_mul]; ring
    _=_ := by rw [show C g*hull r=literalDensity x from (density_splits x R).symm]

private theorem actualJacobiZero (x : V8) (S : SelectedRoot x) :
    quad (physicalWeight x) (Xsite x) jac5=0 ∧ quad (physicalWeight x) (Xsite x) jac6=0 := by
  let D := literalDensity x
  obtain ⟨j5,j6,_⟩ := jacobi_orthogonal (show D.natDegree≤4 from density_degree _ _)
  have com (p : P) : densMoment D p=densMoment p D := by
    simp only [densMoment_apply]
    congr 1
    ring
  constructor
  · rw [←actual_density_through_six x S jac5 (jac5_degree.trans (by decide : 5≤6))]
    exact (com _).trans j5
  · rw [←actual_density_through_six x S jac6 jac6_degree]
    exact (com _).trans j6

/-- The actual selected real parameters yield twelve distinct scalar
nodes with ordinary degree-twelve quadrature and a strictly negative
normalized next bush. The physical eighteen-stage matrix is separate. -/
theorem exists_actual_scalar_rule :
    ∃ (x : V8) (r : Fin 4→ℝ), SelectedRoot x ∧ DensityRoots x r ∧
      Function.Injective (actualNodes x r) ∧
      (∀ P : ℝ[X], P.natDegree≤12 →
        quad (cardWeight (actualNodes x r)) (actualNodes x r) P=integral01 P) ∧
      14*quad (cardWeight (actualNodes x r)) (actualNodes x r) ((1-X)^13)<1 := by
  obtain ⟨x,S⟩ := exists_selected_root
  obtain ⟨r,R⟩ := four_real_density_roots x S.inBox
  let t := Xsite x
  let ell := physicalWeight x
  let z := actualNodes x r
  let c := (literalDensity x).coeff 4
  obtain ⟨j5,j6⟩ := actualJacobiZero x S
  have g : c≠0 := (actual_density_lead_pos x S.inBox).ne'
  have inj := actual_nodes_distinct x S.inBox R
  have f := actual_hull_factor x S.inBox R
  obtain ⟨pure,_⟩ := analytic_scalar_from_density t ell j5 j6 z inj c g f
  have b := order14_scalar_from_density t ell j5 j6 z inj c g f
  have lt := b.trans_lt (actual_next_bush_neg x S.inBox)
  exact ⟨x,r,S,R,inj,pure,sub_neg.mp lt⟩

#print axioms exists_actual_scalar_rule
#print axioms four_real_density_roots
#print axioms actual_nodes_distinct
#print axioms actual_hull_factor

end
end RKResearch.Certified.Graded.DIRK13Density
