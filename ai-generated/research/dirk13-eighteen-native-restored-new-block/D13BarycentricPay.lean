module

public import D13TapSolve
public import RKCert.ReviewedNative.DIRK13HermitePolynomial
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Density

open RKResearch D13RationalRoot
open D13RationalRoot.PhysicalIntervals Polynomial
open scoped Polynomial Matrix BigOperators
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

def siteIndex (i : Fin 6) : Fin 12 := Fin.castAdd 4 (Fin.natAdd 2 i)
def properSlot (i : Fin 8) : Fin 12 := Fin.castAdd 2 (Fin.natAdd 2 i)
def properNodes (x : V8) (r : Fin 4→ℝ) : Fin 8→ℝ := actualNodes x r ∘ properSlot
def properHead (x : V8) (r : Fin 4→ℝ) : Fin 8→ℝ :=
  ![head x 0,head x 1,head x 2,head x 3,head x 4,head x 5,newHead x r 0,newHead x r 1]

private theorem properHead_append (x : V8) (r : Fin 4→ℝ) :
    properHead x r=Fin.append (head x) (fun i : Fin 2=>newHead x r (i.castLE (by decide))) := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem actual_prescribed_at (x : V8) (r : Fin 4→ℝ) (i : Fin 6) :
    actualNodes x r (siteIndex i)=Xsite x i := by
  simp only [actualNodes,siteIndex,Fin.append_left,Fin.append_right]

def nodeCofactor (v : Fin n→ℝ) (i : Fin n) : P := Lagrange.nodal (Finset.univ.erase i) v

theorem cof_division (t : Fin n→ℝ) (j : Fin n) :
    hull t=(X-C (t j))*nodeCofactor t j :=
  Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ j)

private theorem weight_at (v : Fin n→ℝ) (f : Fin n→ℝ) (j : Fin n) :
    quad f v (nodeCofactor v j)=f j*(nodeCofactor v j).eval (v j) := by
  rw [quad_apply,Finset.sum_eq_single j]
  · intro i _ ij
    have e := Lagrange.eval_nodal_at_node (v:=v) (Finset.mem_erase.mpr ⟨ij,Finset.mem_univ _⟩)
    rw [show (nodeCofactor v j).eval (v i)=0 from e,mul_zero]
  · simp

private theorem ordinary_diff (t : Fin n→ℝ) (hn : Function.Injective t) (i : Fin n) :
    difference t i≠0 := by
  rw [difference,Lagrange.eval_nodal,Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (fun e=>(Finset.mem_erase.mp hj).1 (hn e).symm)

private theorem unfolded_clock (x : V8) (i : Fin 6) :
    ∏ j : Fin 6, (if j=i then 1 else clock x i-clock x j)=
      ∏ j ∈ (Finset.univ : Finset (Fin 6)).erase i, (clock x i-clock x j) := by
  classical
  rw [←Finset.mul_prod_erase _ (fun j => if j=i then 1 else clock x i-clock x j)
    (Finset.mem_univ i),ite_eq_left rfl,one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.mem_erase.mp hj).1]

/-- At each of the six fixed proper sites the cofactor mass is the
exact coefficient prescribed by the selected Jacobi data. The
unscaled density was multiplied by s⁴ in the native scalar packet. -/
theorem prescribed_cofactor_link (x : V8) (S : SelectedRoot x) {r : Fin 4→ℝ}
    (R : DensityRoots x r) (i : Fin 6) :
    cofactor (actualNodes x r) (siteIndex i)*head x i=
      -((s x)^4*((literalDensity x).coeff 4)⁻¹)*Xsite x i := by
  let g := (literalDensity x).coeff 4
  let D := literalDensity x
  let Q := nodeCofactor (Xsite x) i
  let U := nodeCofactor (actualNodes x r) (siteIndex i)
  have z := actual_hull_factor x S.inBox R
  rw [cof_division (actualNodes x r) (siteIndex i),actual_prescribed_at,
    cof_division (Xsite x) i] at z
  change (X-C (Xsite x i))*U=C g⁻¹*(X*(X-1)*((X-C (Xsite x i))*Q)*D) at z
  have eqU : U=C g⁻¹*(X*(X-1)*Q*D) := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero (Xsite x i))
    rw [z]
    ring
  have degQ : Q.natDegree≤6 := by
    simp only [Q,nodeCofactor,Lagrange.natDegree_nodal,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
    decide
  have M := actual_density_through_six x S Q degQ
  rw [show quad (physicalWeight x) (Xsite x) Q=physicalWeight x i*Q.eval (Xsite x i)
      from weight_at _ _ _] at M
  have em : cofactor (actualNodes x r) (siteIndex i)=
      -g⁻¹*(physicalWeight x i*Q.eval (Xsite x i)) := by
    change integral01 U=_
    rw [eqU,show X*(X-1)*Q*D= -(D*betaWeight*Q) by rw [betaWeight]; ring,
      ←smul_eq_C_mul,map_smul,map_neg,←densMoment_apply]
    change g⁻¹ * -densMoment D Q=_
    rw [show densMoment D Q=physicalWeight x i*Q.eval (Xsite x i) from M]
    ring
  let E := ∏ j ∈ (Finset.univ : Finset (Fin 6)).erase i, (clock x i-clock x j)
  have pp : Q.eval (Xsite x i)=(s x)^5*E := by
    simp only [Q,nodeCofactor,Lagrange.eval_nodal,Xsite,←mul_sub,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,E]
  have en : E≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    intro e
    have c : Xsite x i=Xsite x j := by simp only [Xsite,e]
    exact (Finset.mem_erase.mp hj).1 ((prescribedDistinct x S.inBox c).symm)
  have headLive : head x i≠0 := by
    intro d
    rw [physicalWeight,d,zero_mul,div_zero,zero_mul,mul_zero] at em
    exact (side_nonzero (actual_cofactor_sign x S.inBox (density_roots_tight x S.inBox R)
      (siteIndex i))) em
  have eqW : physicalWeight x i=clock x i/(head x i*E) := by
    rw [physicalWeight,unfolded_clock]
  rw [em,eqW,pp]
  change (-g⁻¹*(clock x i/(head x i*E)*((s x)^5*E)))*head x i =
    -((s x)^4*g⁻¹)*(s x*clock x i)
  have gn : g≠0 := (actual_density_lead_pos x S.inBox).ne'
  field_simp [en,headLive,gn] <;> ring

private theorem properSite_split (x : V8) (r : Fin 4→ℝ) :
    properNodes x r=Fin.append (Xsite x) (fun i : Fin 2=>r (i.castLE (by decide))) := by
  funext i
  fin_cases i <;> rfl

private theorem prodAppend {l m : ℕ} (a : Fin l→ℝ) (b : Fin m→ℝ) :
    hull (Fin.append a b)=hull a*hull b := by
  simp only [hull,Lagrange.nodal_eq]
  rw [Fin.prod_univ_add (a:=l) (b:=m)]
  simp only [Fin.append_left,Fin.append_right]

private theorem actual_hull_barycentric (x : V8) (r : Fin 4→ℝ) :
    hull (actualNodes x r)=X*(X-1)*(X-C (r 2))*(X-C (r 3))*hull (properNodes x r) := by
  change hull (Fin.append (Fin.append (![0,1]:Fin 2→ℝ) (Xsite x)) r)=_
  rw [prodAppend,prodAppend,properSite_split,prodAppend]
  have H2 : hull (![0,1]:Fin 2→ℝ)=X*(X-1) := by
    simp only [hull,Lagrange.nodal_eq,Fin.prod_univ_succ,Fin.prod_univ_zero]
    norm_num
  have HR : hull r=hull (fun i : Fin 2=>r (i.castLE (by decide))) *
      ((X-C (r 2))*(X-C (r 3))) := by
    simp only [hull,Lagrange.nodal_eq,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    change (X-C (r 0))*((X-C (r 1))*((X-C (r 2))*(X-C (r 3))))=_
    rw [mul_assoc]
    have a : (0:Fin 2).castLE (by decide : 2≤4)=(0:Fin 4) := Fin.ext rfl
    have b : (Fin.succ (0:Fin 1)).castLE (by decide : 2≤4)=(1:Fin 4) := Fin.ext rfl
    rw [a,b]
  rw [H2,HR]
  ac_rfl

def newC (x : V8) (r : Fin 4→ℝ) : Fin 10→ℝ := fun i=>1-newX x r i
def actualB (r : Fin 4→ℝ) : P := DIRK13Hermite.copyHull 0 (oldCopyA r) (oldCopyB r)

private theorem proper_derivative (x : V8) (r : Fin 4→ℝ) (i : Fin 8) :
    difference (actualNodes x r) (properSlot i)=
      -properNodes x r i*(actualB r).eval (1-properNodes x r i)*difference (properNodes x r) i := by
  let X0 := properNodes x r i
  have full := Lagrange.eval_nodal_derivative_eval_node_eq
    (v:=actualNodes x r) (Finset.mem_univ (properSlot i))
  have part := Lagrange.eval_nodal_derivative_eval_node_eq
    (v:=properNodes x r) (Finset.mem_univ i)
  change ((hull (actualNodes x r)).derivative).eval X0=difference (actualNodes x r) (properSlot i) at full
  change ((hull (properNodes x r)).derivative).eval X0=difference (properNodes x r) i at part
  rw [←full,actual_hull_barycentric,derivative_mul,eval_add,eval_mul,eval_mul,
    hull_at_site (properNodes x r) i,part,mul_zero,zero_add]
  simp only [eval_mul,eval_sub,eval_one,eval_X,eval_C,actualB,DIRK13Hermite.copyHull,oldCopyA,oldCopyB]
  ring

theorem barycentric_sum_zero (t : Fin 8→ℝ) (ht : Function.Injective t) (p : P)
    (dp : p.natDegree≤6) : (∑ i, p.eval (t i)/difference t i)=0 := by
  have hdeg : p.degree<((Finset.univ : Finset (Fin 8)).card : WithBot Nat) := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree<8 by omega))
  have z := Lagrange.coeff_eq_sum (v:=t) ht.injOn hdeg
  have low : p.coeff 7=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  change p.coeff 7=_ at z
  rw [low] at z
  simpa only [difference,Lagrange.eval_nodal] using z.symm

private theorem properSlot_injective : Function.Injective properSlot := by
  intro i j e
  apply Fin.ext
  have h := congrArg Fin.val e
  change 2+i.val=2+j.val at h
  omega

private theorem properSlot_nz (i : Fin 8) : properSlot i≠(0:Fin 12) := by
  intro e
  have h := congrArg Fin.val e
  change 2+i.val=0 at h
  omega

private theorem proper_distinct (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : DensityRoots x r) : Function.Injective (properNodes x r) :=
  (actual_nodes_distinct x hx R).comp properSlot_injective

private theorem proper_nonzero (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : DensityRoots x r) (j : Fin 8) : properNodes x r j≠0 := by
  intro z
  exact properSlot_nz j (actual_nodes_distinct x hx R (show (actualNodes x r) (properSlot j) =
    (actualNodes x r) 0 from z))

private theorem proper_cof_shape (x : V8) (S : SelectedRoot x) {r : Fin 4→ℝ}
    (R : DensityRoots x r) (j : Fin 8) :
    cofactor (actualNodes x r) (properSlot j)*properHead x r j=
      -((s x)^4*((literalDensity x).coeff 4)⁻¹)*properNodes x r j := by
  have RT := density_roots_tight x S.inBox R
  refine Fin.addCases (motive:=fun (j : Fin (6+2))=>
    cofactor (actualNodes x r) (properSlot j)*properHead x r j=
    -((s x)^4*((literalDensity x).coeff 4)⁻¹)*properNodes x r j) ?_ ?_ j
  · intro t
    have E : properSlot (Fin.castAdd 2 t)=siteIndex t := Fin.ext rfl
    rw [properNodes,Function.comp_apply,properHead_append,Fin.append_left,E,actual_prescribed_at]
    exact prescribed_cofactor_link x S R t
  · intro t
    let u := t.castLE (by decide : 2≤4)
    let v := Fin.natAdd 8 u
    let m := cofactor (actualNodes x r) v
    have E : properSlot (Fin.natAdd 6 t)=v := by
      apply Fin.ext
      change 2+(6+t.val)=8+t.val
      omega
    have F : actualNodes x r v=r u := Fin.append_right _ _ _
    rw [properNodes,Function.comp_apply,properHead_append,Fin.append_right,E,F]
    have mz : m≠0 := side_nonzero (actual_cofactor_sign x S.inBox RT v)
    change m*(-(((s x)^4*((literalDensity x).coeff 4)⁻¹*r u)*m⁻¹))=_
    field_simp [mz]

theorem barycentric_literal_weight (x : V8) (S : SelectedRoot x) {r : Fin 4→ℝ}
    (R : DensityRoots x r) (i : Fin 8) :
    cardWeight (actualNodes x r) (properSlot i)*properHead x r i*
      ((actualB r).eval (1-properNodes x r i)) =
      ((s x)^4*((literalDensity x).coeff 4)⁻¹)/difference (properNodes x r) i := by
  have dx := proper_derivative x r i
  have fullNz := ordinary_diff (actualNodes x r) (actual_nodes_distinct x S.inBox R) (properSlot i)
  have partNz := ordinary_diff (properNodes x r) (proper_distinct x S.inBox R) i
  have xNz := proper_nonzero x S.inBox R i
  have bNz : (actualB r).eval (1-properNodes x r i)≠0 := by
    intro e
    rw [e,mul_zero,zero_mul] at dx
    exact fullNz dx
  rw [card_as_cofactor]
  calc
    _= (cofactor (actualNodes x r) (properSlot i)*properHead x r i)*
        ((actualB r).eval (1-properNodes x r i))/difference (actualNodes x r) (properSlot i) := by ring
    _=_ := by
      rw [proper_cof_shape x S R,dx]
      field_simp [xNz,bNz,partNz]

private theorem aggregate_spread (x : V8) (r : Fin 4→ℝ) (f : ℝ→ℝ) :
    (∑ i : Fin 10,(newWeight x r i*newH x r i)*f (newX x r i))=
    ∑ i : Fin 8,(cardWeight (actualNodes x r) (properSlot i)*properHead x r i)*f (properNodes x r i) := by
  norm_num [newWeight,newH,newSlot,newX,properNodes,properHead,properSlot,head,
    Fin.sum_univ_succ,k,h,fifthAmp,lit0,lit2] <;> ring

/-- All seven signed physical H-moments, with the actual repeated-site
weights and with no positivity assumption. The reflected clock change
does not change the degree-six scalar budget. -/
theorem literal_H_paid (x : V8) (S : SelectedRoot x) {r : Fin 4→ℝ}
    (R : DensityRoots x r) (f : P) (df : f.natDegree≤6) :
    row (newWeight x r*newH x r) (DIRK13Hermite.ev (newC x r) (actualB r*f))=0 := by
  let q := f.comp (1-X)
  have d1 : (1-X:P).natDegree≤1 := by
    simpa only [max_self] using natDegree_sub_le_of_le
      (show (1:P).natDegree≤1 by simp) (show (X:P).natDegree≤1 by simp)
  have dq : q.natDegree≤6 :=
    natDegree_comp_le.trans ((Nat.mul_le_mul df d1).trans (by decide))
  have CQ (u : ℝ) : q.eval u=f.eval (1-u) := by
    simp only [q,eval_comp,eval_sub,eval_one,eval_X]
  have eq := aggregate_spread x r (fun z=>(actualB r).eval (1-z)*f.eval (1-z))
  simp only [row_apply,dotProduct,Pi.mul_apply,DIRK13Hermite.ev_fun,eval_mul,newC]
  rw [eq]
  calc
    _=((s x)^4*((literalDensity x).coeff 4)⁻¹)*
        (∑ i : Fin 8,q.eval (properNodes x r i)/difference (properNodes x r) i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [CQ,←mul_assoc,barycentric_literal_weight x S R i]
      ring
    _=0 := by rw [barycentric_sum_zero _ (proper_distinct x S.inBox R) q dq,mul_zero]

theorem literal_G_paid (x : V8) (r : Fin 4→ℝ) (f : P) :
    row (newWeight x r*newG) (DIRK13Hermite.ev (newC x r) f)=0 := by
  norm_num [row_apply,dotProduct,Pi.mul_apply,DIRK13Hermite.ev_fun, newWeight,newG,newC,newX,
    newSlot,Fin.sum_univ_succ] <;> ring

theorem proper_copy_a_ne_zero (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : DensityRoots x r) : oldCopyA r≠0 := actual_a_nonzero (density_roots_tight x hx R)

theorem proper_copy_b_ne_zero (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : DensityRoots x r) : oldCopyB r≠0 := by
  intro h
  have z : r 3=1 := by unfold oldCopyB at h; linarith
  have e : actualNodes x r 11=actualNodes x r 1 := z
  exact (by decide : (11:Fin 12)≠1) (actual_nodes_distinct x hx R e)

theorem proper_copy_sep (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ}
    (R : DensityRoots x r) : oldCopyB r≠oldCopyA r := by
  intro h
  have z : r 3=r 2 := by unfold oldCopyA oldCopyB at h; linarith
  have e : actualNodes x r 11=actualNodes x r 10 := z
  exact (by decide : (11:Fin 12)≠10) (actual_nodes_distinct x hx R e)

theorem literal_copy_pay (x : V8) (S : SelectedRoot x) {r : Fin 4→ℝ}
    (R : DensityRoots x r) :
    DIRK13Hermite.CopyPay (newC x r) (newWeight x r*newG) (newWeight x r*newH x r)
      (1-newC x r) 0 (oldCopyA r) (oldCopyB r) where
  ba := proper_copy_a_ne_zero x S.inBox R
  da := proper_copy_b_ne_zero x S.inBox R
  db := proper_copy_sep x S.inBox R
  reflect := rfl
  localG := literal_G_paid x r
  spread := fun j hj=>literal_H_paid x S R (X^j) (by simpa using hj)

#print axioms prescribed_cofactor_link
#print axioms barycentric_literal_weight
#print axioms literal_H_paid
#print axioms literal_copy_pay

end
end RKResearch.Certified.Graded.DIRK13Density
