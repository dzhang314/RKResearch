module
public import ERKThreeLivingRawLateMarkerScalar
public import ERKThreeLivingRawLateRank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch Module Polynomial
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K}

/-- The actual stage operator corresponding to the polynomial Fubini
identity, A²+AC−CA. It is not zero for arbitrary actual stages. -/
def rawPrefixFubiniDefect (A : Matrix (Fin (s+1)) (Fin (s+1)) K) :
    (Fin (s+1)→K) →ₗ[K] (Fin (s+1)→K) :=
  (mat A).comp (mat A)+(mat A).comp (diag (nodes A))-(diag (nodes A)).comp (mat A)

omit [CharZero K] in
theorem raw_prefix_fubini_defect_apply (w : Fin (s+1)→K) :
    rawPrefixFubiniDefect A w =
      mat A (mat A w)+mat A (diag (nodes A) w)-diag (nodes A) (mat A w) := rfl

omit [CharZero K] in
private theorem model_clock {m : ℕ} {w : Fin (s+1)→K} {P : K[X]}
    (h : w-evalNodes A P∈zeroSpace A m) :
    diag (nodes A) w-evalNodes A (X*P)∈zeroSpace A (m+1) := by
  have e : evalNodes A (X*P)=diag (nodes A) (evalNodes A P) := by
    funext j
    simp only [evalNodes_apply,eval_mul,eval_X,diag_apply]
  rw [e,←map_sub]
  exact diag_zeroSpace A m h

private theorem model_advance {m : ℕ} {w : Fin (s+1)→K} {P : K[X]}
    (d : P.natDegree≤m) (h : w-evalNodes A P∈zeroSpace A m) :
    mat A w-evalNodes A (primitive P)∈zeroSpace A (m+1) := by
  have first := mat_zeroSpace_charZero A m h
  change mat A (w-evalNodes A P)∈zeroSpace A (m+1) at first
  rw [map_sub] at first
  have a := (zeroSpace A (m+1)).add_mem first (primitive_defect A P d)
  have e : (mat A w-mat A (evalNodes A P))+
      (mat A (evalNodes A P)-evalNodes A (primitive P))=mat A w-evalNodes A (primitive P) := by
    abel
  rwa [e] at a

omit [CharZero K] in
private theorem model_add {m : ℕ} {u v : Fin (s+1)→K} {P Q : K[X]}
    (h : u-evalNodes A P∈zeroSpace A m) (k : v-evalNodes A Q∈zeroSpace A m) :
    (u+v)-evalNodes A (P+Q)∈zeroSpace A m := by
  rw [map_add,show (u+v)-(evalNodes A P+evalNodes A Q)=
    (u-evalNodes A P)+(v-evalNodes A Q) from by abel]
  exact (zeroSpace A m).add_mem h k

omit [CharZero K] in
private theorem model_sub {m : ℕ} {u v : Fin (s+1)→K} {P Q : K[X]}
    (h : u-evalNodes A P∈zeroSpace A m) (k : v-evalNodes A Q∈zeroSpace A m) :
    (u-v)-evalNodes A (P-Q)∈zeroSpace A m := by
  rw [map_sub,show (u-v)-(evalNodes A P-evalNodes A Q)=
    (u-evalNodes A P)-(v-evalNodes A Q) from by abel]
  exact (zeroSpace A m).sub_mem h k

omit [CharZero K] in
private theorem model_smul {m : ℕ} {u : Fin (s+1)→K} {P : K[X]}
    (a : K) (h : u-evalNodes A P∈zeroSpace A m) :
    a • u-evalNodes A (a • P)∈zeroSpace A m := by
  rw [map_smul,←smul_sub]
  exact (zeroSpace A m).smul_mem _ h

omit [CharZero K] in
private theorem strict_zero_advance (strict : ∀ i j,i≤j→A i j=0)
    {w : Fin (s+1)→K} {i : Fin (s+1)} (old : ∀ j < i,w j=0) : mat A w i=0 := by
  change (∑ j : Fin (s+1),A i j*w j)=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases prev : j < i
  · rw [old j prev,mul_zero]
  · rw [strict i j (le_of_not_gt prev),zero_mul]

private theorem fubini_pure {m : ℕ} {w : Fin (s+1)→K} {P : K[X]}
    (d : P.natDegree≤m) (h : w-evalNodes A P∈zeroSpace A m) :
    rawPrefixFubiniDefect A w∈zeroSpace A (m+1+1) := by
  have a1 := model_advance d h
  have ca := model_clock a1
  have aa := model_advance (primitive_natDegree_le d) a1
  have dd : (X*P).natDegree≤m+1 := by
    exact (natDegree_mul_le_of_le natDegree_X.le d).trans (by omega)
  have ac := model_advance dd (model_clock h)
  have q := model_sub (model_add aa ac) ca
  rw [raw_prefix_polynomial_fubini,sub_self,map_zero,sub_zero] at q
  exact q

omit [CharZero K] in
private theorem fubini_zero_through
    (strict : ∀ i j,i≤j→A i j=0) {w : Fin (s+1)→K} {r i : Fin (s+1)}
    (old : ∀ j < r,w j=0) (hi : i≤r) :
    rawPrefixFubiniDefect A w i=0 := by
  have az (j : Fin (s+1)) (hj : j≤r) : mat A w j=0 :=
    strict_zero_advance strict (fun l lj=>old l (lj.trans_le hj))
  have aa : mat A (mat A w) i=0 :=
    strict_zero_advance strict (fun l li=>az l (li.le.trans hi))
  have ca : mat A (diag (nodes A) w) i=0 := by
    apply strict_zero_advance strict
    intro j jr
    rw [diag_apply,old j (jr.trans_le hi),mul_zero]
  change mat A (mat A w) i+mat A (diag (nodes A) w) i-
    (diag (nodes A) (mat A w)) i=0
  rw [aa,ca,diag_apply,az i hi,mul_zero,add_zero,sub_zero]

/-- Pay the actual operator identities from a true first cubic marker,
the detected pure quintic, and the one-dimensional remaining sextic.
The clock-zero rows between the marker and the first nonzero receiver
may repeat arbitrarily. No sign, alignment, or terminal-axis premise. -/
theorem raw_prefix_genuine_late_operator_relations
    (strict : ∀ i j,i≤j→A i j=0)
    (f5 : finrank K (zeroSpace A 5)=5) (f6 : finrank K (zeroSpace A 6)≤6)
    {r i : Fin (s+1)} (ri : r < i) (x0 : nodes A i≠0)
    (clock : nodes A r=nodes A i)
    (detect : ∀ w∈zeroSpace A 5,(∀ l < r,w l=0) → w=0)
    (cleanI : ∀ w∈zeroSpace A 6,w i=0)
    (between : ∀ l, r < l → l < i → nodes A l=0 ∧ ∀ w∈zeroSpace A 6,w l=0)
    {g : Fin (s+1)→K} {e : K} (en : e≠0)
    (before : ∀ l < i,g l=if l=r then 1 else 0)
    (gModel : g-evalNodes A (rawPrefixCubic (e*(nodes A i)^2/5) (-(e*nodes A i)) e)∈
      zeroSpace A 3) :
    rawPrefixFubiniDefect A g=0 ∧
    ((10:K) • mat A (diag (nodes A) g)+
        (diag (nodes A) (diag (nodes A) g)-(nodes A i) • diag (nodes A) g)+
        (2*nodes A i) • mat A g-(12:K) • diag (nodes A) (mat A g)=0) ∧
    rawPrefixFubiniDefect A (diag (nodes A) g)=0 ∧
    rawPrefixFubiniDefect A (mat A g)=0 := by
  classical
  let x := nodes A i
  let P := rawPrefixCubic (e*x^2/5) (-(e*x)) e
  let Q := rawPrefixLateMarkerModel e x
  let C := diag (nodes A)
  let H := (-(3*x^2/5)) • C g+(6*x^2/5) • mat A g+(7*x/5) • C (C g)-
    (24*x/5) • C (mat A g)
  let W := C (C (C g))-(6:K) • mat A (C (C g))-H
  have gr : g r=1 := by simpa using before r ri
  have gOld (l : Fin (s+1)) (lr : l < r) : g l=0 := by
    rw [before l (lr.trans ri),ite_eq_right (ne_of_lt lr)]
  have aOld (l : Fin (s+1)) (lr : l < r) : mat A g l=0 :=
    strict_zero_advance strict (fun j jl=>gOld j (jl.trans lr))
  have cgOld (l : Fin (s+1)) (lr : l < r) : C g l=0 := by
    change (diag (nodes A) g) l=0
    rw [diag_apply,gOld l lr,mul_zero]
  have ccgOld (l : Fin (s+1)) (lr : l < r) : C (C g) l=0 := by
    change (diag (nodes A) (C g)) l=0
    rw [diag_apply,cgOld l lr,mul_zero]
  have c3Old (l : Fin (s+1)) (lr : l < r) : C (C (C g)) l=0 := by
    change (diag (nodes A) (C (C g))) l=0
    rw [diag_apply,ccgOld l lr,mul_zero]
  have caOld (l : Fin (s+1)) (lr : l < r) : C (mat A g) l=0 := by
    change (diag (nodes A) (mat A g)) l=0
    rw [diag_apply,aOld l lr,mul_zero]
  have acOld (l : Fin (s+1)) (lr : l < r) : mat A (C g) l=0 :=
    strict_zero_advance strict (fun j jl=>cgOld j (jl.trans lr))
  have HOld (l : Fin (s+1)) (lr : l < r) : H l=0 := by
    simp only [H,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,cgOld l lr,aOld l lr,
      ccgOld l lr,caOld l lr,smul_zero,add_zero,sub_zero]
  have d3 : P.natDegree≤3 := raw_prefix_cubic_degree _ _ _
  have dCX : (X*P).natDegree≤4 := natDegree_mul_le_of_le natDegree_X.le d3
  have dJ : (primitive P).natDegree≤4 := primitive_natDegree_le d3
  have dCCX : (X^2*P).natDegree≤5 := by
    have n : ((X:K[X])^2).natDegree≤2 := by rw [natDegree_pow,natDegree_X,mul_one]
    exact natDegree_mul_le_of_le n d3
  have pg : g-evalNodes A P∈zeroSpace A 3 := gModel
  have cg : C g-evalNodes A (X*P)∈zeroSpace A 4 := model_clock pg
  have ag : mat A g-evalNodes A (primitive P)∈zeroSpace A 4 := model_advance d3 pg
  have ccg : C (C g)-evalNodes A (X^2*P)∈zeroSpace A 5 := by
    simpa only [C,pow_two,mul_assoc] using model_clock cg
  have acg := model_advance dCX cg
  have cag := model_clock ag
  have c3g : C (C (C g))-evalNodes A (X^3*P)∈zeroSpace A 6 := by
    have z : (X:K[X])*(X^2*P)=X^3*P := by ring
    simpa only [z] using model_clock ccg
  have accg := model_advance dCCX ccg
  have cg5 := zeroSpace_mono A (by decide : 4≤5) cg
  have ag5 := zeroSpace_mono A (by decide : 4≤5) ag
  obtain ⟨Qfrom6,Qfrom5⟩ := raw_prefix_late_marker_model_scalar e x
  have h5 : H-evalNodes A Q∈zeroSpace A 5 := by
    rw [show Q=_ from Qfrom5]
    exact model_sub (model_add (model_add (model_smul _ cg5) (model_smul _ ag5))
      (model_smul _ ccg)) (model_smul _ cag)
  obtain ⟨qd,q0,qj⟩ := raw_prefix_late_marker_model_receipts e x
  have actualTap (w : Fin (s+1)→K)
      (old : ∀ l < i,l≠r → w l=0) : mat A w i=A i r*w r := by
    change (∑ l : Fin (s+1),A i l*w l)=_
    apply Finset.sum_eq_single_of_mem r (Finset.mem_univ r)
    intro l _ lr
    by_cases li : l < i
    · rw [old l li lr,mul_zero]
    · rw [strict i l (le_of_not_gt li),zero_mul]
  have aG : mat A g i=A i r := by
    rw [actualTap g (fun l li lr=>by rw [before l li,ite_eq_right lr]),gr,mul_one]
  have hOnly (l : Fin (s+1)) (li : l < i) (lr : l≠r) : H l=0 := by
    rcases lt_or_gt_of_ne lr with old|fresh
    · exact HOld l old
    · obtain ⟨atZ,clean⟩ := between l fresh li
      have eq : H l=Q.eval (nodes A l) :=
        sub_eq_zero.mp (clean _ (zeroSpace_mono A (by decide : 5≤6) h5))
      rw [eq,atZ]
      exact q0
  have hInt : mat A H i=(primitive Q).eval x := sub_eq_zero.mp (cleanI _ (model_advance qd h5))
  have aInt : mat A g i=(primitive P).eval x :=
    sub_eq_zero.mp (cleanI _ (zeroSpace_mono A (by decide : 4≤6) ag))
  have tap : A i r=e*x^4/60 := aG.symm.trans (aInt.trans (raw_prefix_cubic_at_old_clock e x).1)
  have tapNZ : A i r≠0 := by
    rw [tap]
    exact div_ne_zero (mul_ne_zero en (pow_ne_zero _ x0)) (by norm_num)
  have Hread : H r=4*x^3/5 := by
    apply mul_left_cancel₀ tapNZ
    rw [←actualTap H hOnly,hInt,qj,tap]
    ring
  have pureW : W∈zeroSpace A 6 := by
    have lin := model_sub (model_sub c3g (model_smul (6:K) accg))
      (zeroSpace_mono A (by decide : 5≤6) h5)
    rw [←Qfrom6,sub_self,map_zero,sub_zero] at lin
    exact lin
  have WOld (l : Fin (s+1)) (lr : l < r) : W l=0 := by
    have acc : mat A (C (C g)) l=0 :=
      strict_zero_advance strict (fun j jl=>ccgOld j (jl.trans lr))
    simp only [W,Pi.sub_apply,Pi.smul_apply,c3Old l lr,acc,HOld l lr,smul_zero,sub_zero]
  have Wread : W r=x^3/5 := by
    have acc : mat A (C (C g)) r=0 := strict_zero_advance strict ccgOld
    change (C (C (C g))-(6:K) • mat A (C (C g))-H) r=x^3/5
    simp only [Pi.sub_apply,Pi.smul_apply,acc,Hread,smul_zero,sub_zero,C,diag_apply,clock,gr]
    change x*(x*(x*1))-4*x^3/5=x^3/5
    ring
  have Wnz : W r≠0 := by rw [Wread]; exact div_ne_zero (pow_ne_zero _ x0) (by norm_num)
  have kill {w : Fin (s+1)→K} (wp : w∈zeroSpace A 6)
      (wOld : ∀ l < r,w l=0) (wr : w r=0) : w=0 :=
    raw_prefix_late_sextic_detected_at_marker f5 f6 detect pureW WOld Wnz wp wOld wr
  have Mg : rawPrefixFubiniDefect A g=0 := detect _ (fubini_pure d3 pg)
    (fun l lr=>fubini_zero_through strict gOld lr.le)
  have MCg : rawPrefixFubiniDefect A (C g)=0 := kill (fubini_pure dCX cg)
    (fun l lr=>fubini_zero_through strict cgOld lr.le) (fubini_zero_through strict cgOld le_rfl)
  have MAg : rawPrefixFubiniDefect A (mat A g)=0 := kill (fubini_pure dJ ag)
    (fun l lr=>fubini_zero_through strict aOld lr.le) (fubini_zero_through strict aOld le_rfl)
  refine ⟨Mg,?_,MCg,MAg⟩
  have eq : (X*(X-Polynomial.C x))*P=X^2*P-x • (X*P) := by
    rw [smul_eq_C_mul]
    ring
  have sec := (raw_prefix_cubic_five_scalar_relations e x).2
  change (10:K) • primitive (X*P)+(X*(X-Polynomial.C x))*P+
    (2*x) • primitive P-(12:K) • (X*primitive P)=0 at sec
  rw [eq] at sec
  have p := model_sub (model_add (model_add (model_smul (10:K) acg)
    (model_sub ccg (model_smul x cg5))) (model_smul (2*x) ag5)) (model_smul (12:K) cag)
  rw [sec,map_zero,sub_zero] at p
  apply detect _ p
  intro l lr
  change ((10:K) • mat A (C g)+(C (C g)-x • C g)+(2*x) • mat A g-
    (12:K) • C (mat A g)) l=0
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,acOld l lr,ccgOld l lr,cgOld l lr,
    aOld l lr,caOld l lr,smul_zero,add_zero,sub_zero]

#print axioms raw_prefix_genuine_late_operator_relations

end
end RKResearch.Certified.Graded
end
