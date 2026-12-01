module
public import ERKThreeLivingRawLateWords
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K}

omit [CharZero K] in
private theorem strict_row_zero (strict : ∀ i j,i≤j→A i j=0)
    {w : Fin (s+1)→K} {i : Fin (s+1)} (old : ∀ j < i,w j=0) : mat A w i=0 := by
  change (∑ j : Fin (s+1),A i j*w j)=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases prev : j < i
  · rw [old j prev,mul_zero]
  · rw [strict i j (le_of_not_gt prev),zero_mul]

omit [CharZero K] in
private theorem strict_row_single (strict : ∀ i j,i≤j→A i j=0)
    {w : Fin (s+1)→K} {i r : Fin (s+1)} (old : ∀ j < i,j≠r → w j=0) :
    mat A w i=A i r*w r := by
  change (∑ j : Fin (s+1),A i j*w j)=_
  apply Finset.sum_eq_single_of_mem r (Finset.mem_univ r)
  intro j _ jr
  by_cases prev : j < i
  · rw [old j prev jr,mul_zero]
  · rw [strict i j (le_of_not_gt prev),zero_mul]

omit [CharZero K] in
private theorem advance_clock_split (x : K) (w : Fin (s+1)→K) (l : Fin (s+1)) :
    mat A (diag (nodes A) w) l=x*mat A w l+mat A (diag (nodes A) w-x • w) l := by
  have h := congrFun (map_sub (mat A) (diag (nodes A) w) (x • w)) l
  rw [map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h
  linear_combination -h

/-- The actual four Fubini relations conflict with the two surviving
physical raw positions. The nonzero quantity is the advance at v of
the shifted marker; no second direct receiver tap is presumed. -/
theorem raw_prefix_late_two_raw_operator_conflict
    (strict : ∀ i j,i≤j→A i j=0)
    {u v : Fin (s+1)} (uv : u<v)
    {x : K} (x0 : x≠0) {g : Fin (s+1)→K}
    (earlyD : ∀ l < v,l≠u → (diag (nodes A) g-x • g) l=0)
    (earlyAD : ∀ l < v,mat A (diag (nodes A) g-x • g) l=0)
    (earlyAG : ∀ l < v,l≠u → (nodes A l-x)*mat A g l=0)
    (earlyAAG : ∀ l < v,l≠u → mat A (mat A g) l=0)
    (bn : mat A (diag (nodes A) g-x • g) v≠0)
    (Mg : rawPrefixFubiniDefect A g=0)
    (second : (10:K) • mat A (diag (nodes A) g)+
        (diag (nodes A) (diag (nodes A) g)-x • diag (nodes A) g)+
        (2*x) • mat A g-(12:K) • diag (nodes A) (mat A g)=0)
    (MCg : rawPrefixFubiniDefect A (diag (nodes A) g)=0)
    (MAg : rawPrefixFubiniDefect A (mat A g)=0) :
    False := by
  let D := diag (nodes A) g-x • g
  let G := mat A g
  let H := mat A G
  let B := mat A D v
  have bn' : B≠0 := bn
  have one : B=A v u*D u := strict_row_single strict earlyD
  have un : D u≠0 := by
    intro z
    apply bn'
    rw [one,z,mul_zero]
  have tx : nodes A u≠x := by
    intro he
    apply un
    change (diag (nodes A) g-x • g) u=0
    rw [Pi.sub_apply,diag_apply,Pi.smul_apply,smul_eq_mul,he,sub_self]
  have gu : g u≠0 := by
    intro h
    apply un
    change (diag (nodes A) g-x • g) u=0
    rw [Pi.sub_apply,diag_apply,Pi.smul_apply,smul_eq_mul,h,mul_zero,mul_zero,sub_self]
  have MD : rawPrefixFubiniDefect A D=0 := by
    dsimp only [D]
    rw [map_sub,map_smul,MCg,Mg,smul_zero,sub_zero]
  have aaD : mat A (mat A D) v=0 := strict_row_zero strict earlyAD
  have caD : mat A (diag (nodes A) D) v=nodes A u*B := by
    rw [strict_row_single strict (r:=u) (fun l lv lu=>by
      rw [diag_apply,show D l=0 from earlyD l lv lu,mul_zero]),diag_apply,one]
    ring
  have same : nodes A u=nodes A v := by
    have q := congrFun MD v
    change mat A (mat A D) v+mat A (diag (nodes A) D) v-
      (diag (nodes A) (mat A D)) v=0 at q
    rw [aaD,caD,diag_apply] at q
    change 0+nodes A u*B-nodes A v*B=0 at q
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (nodes A u-nodes A v)*B=0 by linear_combination q)).resolve_right bn'
  have Gform (l : Fin (s+1)) :
      H l=nodes A l*G l-mat A (diag (nodes A) g) l := by
    have t := congrFun Mg l
    change H l+mat A (diag (nodes A) g) l-(diag (nodes A) G) l=0 at t
    rw [diag_apply] at t
    linear_combination t
  have secondAt (l : Fin (s+1)) :
      10*mat A (diag (nodes A) g) l+
        (nodes A l^2*g l-x*nodes A l*g l)+(2*x)*G l-12*nodes A l*G l=0 := by
    have t := congrFun second l
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,diag_apply] at t
    change 10*mat A (diag (nodes A) g) l+
      (nodes A l*(nodes A l*g l)-x*(nodes A l*g l))+(2*x)*G l-
      12*(nodes A l*G l)=0 at t
    linear_combination t
  have advanceCgU : mat A (diag (nodes A) g) u=x*G u := by
    have h := advance_clock_split (A:=A) x g u
    rw [earlyAD u uv,add_zero] at h
    exact h
  have Hun : H u=(nodes A u-x)*G u := by
    have p := Gform u
    rw [advanceCgU] at p
    linear_combination p
  have Gug : G u=nodes A u*g u/12 := by
    have p := secondAt u
    rw [advanceCgU] at p
    have c : (nodes A u-x)*(nodes A u*g u-12*G u)=0 := by linear_combination p
    have c' := (mul_eq_zero.mp c).resolve_left (sub_ne_zero.mpr tx)
    linear_combination (-1/12)*c'
  have cG_early (l : Fin (s+1)) (lv : l<v) (lu : l≠u) :
      (diag (nodes A) G-x • G) l=0 := by
    rw [Pi.sub_apply,diag_apply,Pi.smul_apply,smul_eq_mul,←sub_mul]
    exact earlyAG l lv lu
  have AHu : mat A H u=0 :=
    strict_row_zero strict (fun l lu=>earlyAAG l (lu.trans uv) (ne_of_lt lu))
  have cAGu : mat A (diag (nodes A) G) u=x*H u := by
    have q := advance_clock_split (A:=A) x G u
    have zero : mat A (diag (nodes A) G-x • G) u=0 :=
      strict_row_zero strict (fun l lu=>cG_early l (lu.trans uv) (ne_of_lt lu))
    rwa [zero,add_zero] at q
  have MAgAt (l : Fin (s+1)) :
      mat A H l+mat A (diag (nodes A) G) l-nodes A l*H l=0 := by
    have q := congrFun MAg l
    change mat A H l+mat A (diag (nodes A) G) l-(diag (nodes A) H) l=0 at q
    rwa [diag_apply] at q
  have cU : nodes A u=0 := by
    have q := MAgAt u
    rw [AHu,cAGu,Hun,Gug] at q
    have h : ((nodes A u-x)^2)*(nodes A u*g u)=0 := by linear_combination (-12)*q
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr tx)))).resolve_right gu
  have cV : nodes A v=0 := same.symm.trans cU
  have Gu0 : G u=0 := by rw [Gug,cU,zero_mul,zero_div]
  have Hu0 : H u=0 := by rw [Hun,Gu0,mul_zero]
  have AHv : mat A H v=0 := by
    apply strict_row_zero strict
    intro l lv
    by_cases same : l=u
    · rw [same,Hu0]
    · exact earlyAAG l lv same
  have cAGv : mat A (diag (nodes A) G) v=x*H v := by
    have q := advance_clock_split (A:=A) x G v
    have zero : mat A (diag (nodes A) G-x • G) v=0 := by
      apply strict_row_zero strict
      intro l lv
      by_cases same : l=u
      · rw [same,Pi.sub_apply,diag_apply,Pi.smul_apply,smul_eq_mul,Gu0,mul_zero,mul_zero,sub_self]
      · exact cG_early l lv same
    rwa [zero,add_zero] at q
  have cgv : mat A (diag (nodes A) g) v=x*G v+B := advance_clock_split (A:=A) x g v
  have readGv : x*G v= -5*B/6 := by
    have q := secondAt v
    rw [cgv,cV] at q
    linear_combination (1/12)*q
  have hv : H v= -B/6 := by
    have q := Gform v
    rw [cgv,cV,readGv] at q
    linear_combination q
  have z : x*H v=0 := by
    have q := MAgAt v
    rw [AHv,cAGv,cV,zero_mul,zero_add,sub_zero] at q
    exact q
  have z0 := (mul_eq_zero.mp z).resolve_left x0
  rw [hv] at z0
  exact (div_ne_zero (neg_ne_zero.mpr bn') (by norm_num)) z0

#print axioms raw_prefix_late_two_raw_operator_conflict

end
end RKResearch.Certified.Graded
end
