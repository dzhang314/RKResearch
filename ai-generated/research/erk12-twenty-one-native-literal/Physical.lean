module

public import Rows
public import Weights
public import RealRoot
public import RKResearch.OrderConditions
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace ERK12Native.Physical
open scoped Matrix
open Finset
set_option maxRecDepth 18000
set_option maxHeartbeats 0

noncomputable def A (v s : ℝ) : Matrix (Fin 21) (Fin 21) ℝ :=
  fun i j => (row i.val).entry v s j.val
noncomputable def b (v s : ℝ) : Fin 21 → ℝ :=
  fun i => weights.entry v s i.val
noncomputable def c (v s : ℝ) : Fin 21 → ℝ :=
  fun i => (clk (cid i.val)).value v s
noncomputable def knot (v s : ℝ) (k : Nat) : ℝ := (clk k).value v s
noncomputable def mass (v s : ℝ) (k : Nat) : ℝ := (group k).value v s

theorem clk_pos (k : Nat) (hk : k<11) : (0:ℝ)<((clk k).den:ℝ) := by
  have h := List.all_eq_true.mp clockDenPos k (List.mem_range.mpr hk)
  exact_mod_cast (of_decide_eq_true h : (0:Int)<(clk k).den)
theorem weights_den : (weights.den:ℝ)≠0 := by
  have h : (0:ℝ)<(weights.den:ℝ) := by exact_mod_cast weightsPos
  exact h.ne'
private theorem one_value (v s : ℝ) : (⟨([1],[]),1⟩ : Reading).value v s=1 := by
  change ((1:ℝ)+v*0+s*0)/1=1
  ring
private theorem zero_value (v s : ℝ) (d : Int) : (⟨zpair,d⟩ : Reading).value v s=0 := by
  simp [Reading.value,pairEv_zero]

theorem strict (v s : ℝ) (i j : Fin 21) (h : i≤j) : A v s i j=0 := by
  have hh : (row i.val).terms.length≤j.val := by rw [row_length _ i.isLt]; exact h
  exact value_unused v s (row i.val) j.val hh

private theorem fin_to_list (n : Nat) (f : Nat→ℝ) :
    (∑ i : Fin n,f i.val)=((List.range n).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ,List.range_succ,List.map_append,
      List.sum_append,List.map_singleton,List.sum_singleton,ih]

theorem actual_clock (v s : ℝ) (i : Fin 21) : (A v s *ᵥ 1) i=c v s i := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [Pi.one_apply,mul_one,A]
  rw [fin_to_list, row_sum_realized v s 21 (row i.val)]
  · have ha : (0:ℝ)<((row i.val).den:ℝ) := by exact_mod_cast row_positive _ i.isLt
    exact Reading.eqSound v s ha.ne' (clk_pos _ (cidBound _ i.isLt)).ne' (row_clock _ i.isLt)
  · rw [row_length _ i.isLt]; omega

theorem unit_mass (v s : ℝ) : ∑ i,b v s i=1 := by
  simp only [b]
  rw [fin_to_list,row_sum_realized v s 21 weights (by rw [weightsLength])]
  exact (Reading.eqSound v s weights_den (by norm_num : ((1:Int):ℝ)≠0) totalOne).trans (one_value _ _)

private theorem selectedValue (v s : ℝ) (k : Nat) :
    (∑ i : Fin 21,if cid i.val=k then b v s i else 0)=mass v s k := by
  let w (p : Pair) : ℝ := (⟨p,weights.den⟩ : Reading).value v s
  let f (p : Nat×Pair) : ℝ := if p.1=k then w p.2 else 0
  let D : List (Nat×Pair) := code.zip weights.terms
  have hD : D.length=21 := by
    simp only [D,List.length_zip,codeBounds.1,weightsLength,min_self]
  have hzero : f (0,zpair)=0 := by simp [f,w,zero_value]
  have hkey (i : Nat) : f (D[i]?.getD (0,zpair)) = if cid i=k then weights.entry v s i else 0 := by
    rw [show D=code.zip weights.terms by rfl, zip_getD code weights.terms
      (codeBounds.1.trans weightsLength.symm) 0 zpair i]
    rfl
  have hh : ((List.range 21).map (fun i=>f (D[i]?.getD (0,zpair)))).sum=(D.map f).sum :=
    sum_getD f (0,zpair) hzero _ _ hD.le
  change (∑ i : Fin 21,if cid i.val=k then weights.entry v s i.val else 0)=_
  rw [fin_to_list 21 (fun i=>if cid i=k then weights.entry v s i else 0)]
  calc
    ((List.range 21).map (fun i=>if cid i=k then weights.entry v s i else 0)).sum
        = (D.map f).sum := by simpa only [hkey] using hh
    _ = ((selected k).map w).sum := (selected_map_sum D w).symm
    _ = mass v s k := (row_sum_map v s ⟨selected k,weights.den⟩).symm

private def label (i : Fin 21) : Fin 11 := ⟨cid i.val,cidBound _ i.isLt⟩
private theorem pull (v s : ℝ) (f : ℝ→ℝ) :
    ∑ i : Fin 21,b v s i*f (c v s i) =
      ∑ k : Fin 11,mass v s k.val*f (knot v s k.val) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := label)
    (fun i _=>Finset.mem_univ _) (fun i=>b v s i*f (c v s i))]
  apply Finset.sum_congr rfl
  intro k _
  have eq : (∑ i : Fin 21 with label i=k,b v s i) = mass v s k.val := by
    rw [Finset.sum_filter]
    simpa only [Fin.ext_iff,label] using selectedValue v s k.val
  rw [←eq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i h
  have hh : cid i.val=k.val := congrArg Fin.val (Finset.mem_filter.mp h).2
  rw [show c v s i=knot v s k.val by simp only [c,knot,hh]]

private theorem zero_groups (v s : ℝ) :
    mass v s 1=0 ∧ mass v s 2=0 ∧ mass v s 3=0 := by
  have h (k : Nat) (e : (group k).eqCheck ⟨zpair,1⟩=true) : mass v s k=0 :=
    (Reading.eqSound v s (a:=group k) (b:=⟨zpair,1⟩) weights_den
      (by norm_num : ((1:Int):ℝ)≠0) e).trans (zero_value _ _ _)
  exact ⟨h 1 nontopZero.1,h 2 nontopZero.2.1,h 3 nontopZero.2.2⟩
private theorem equal_groups (v s : ℝ) :
    mass v s 0=mass v s 4 ∧ mass v s 5=mass v s 6 ∧
    mass v s 7=mass v s 8 ∧ mass v s 9=mass v s 10 := by
  have g (i j : Nat) (h : (group i).eqCheck (group j)=true) : mass v s i=mass v s j :=
    Reading.eqSound v s (a:=group i) (b:=group j) weights_den weights_den h
  exact ⟨g 0 4 symmetricGroups.1,g 5 6 symmetricGroups.2.1,
    g 7 8 symmetricGroups.2.2.1,g 9 10 symmetricGroups.2.2.2⟩

theorem paired_sum (v s : ℝ) (f : ℝ→ℝ) :
    ∑ i : Fin 21,b v s i * f ((A v s *ᵥ 1) i) =
    mass v s 0*(f (knot v s 0)+f (knot v s 4))+
    mass v s 5*(f (knot v s 5)+f (knot v s 6))+
    mass v s 7*(f (knot v s 7)+f (knot v s 8))+
    mass v s 9*(f (knot v s 9)+f (knot v s 10)) := by
  simp only [actual_clock]
  rw [pull v s f,Fin.sum_univ_eq_sum_range (fun k=>mass v s k*f (knot v s k)) 11]
  rw [Finset.sum_range_succ (fun k=>mass v s k*f (knot v s k)) 10,
    Finset.sum_range_succ (fun k=>mass v s k*f (knot v s k)) 9,
    Finset.sum_range_succ (fun k=>mass v s k*f (knot v s k)) 8,
    Finset.sum_range_succ (fun k=>mass v s k*f (knot v s k)) 7,
    Finset.sum_range_succ (fun k=>mass v s k*f (knot v s k)) 6,
    Finset.sum_range_succ (fun k=>mass v s k*f (knot v s k)) 5,
    Finset.sum_range_succ (fun k=>mass v s k*f (knot v s k)) 4,
    Finset.sum_range_succ (fun k=>mass v s k*f (knot v s k)) 3,
    Finset.sum_range_succ (fun k=>mass v s k*f (knot v s k)) 2,
    Finset.sum_range_succ (fun k=>mass v s k*f (knot v s k)) 1,
    Finset.sum_range_succ (fun k=>mass v s k*f (knot v s k)) 0,Finset.sum_range_zero]
  obtain ⟨z1,z2,z3⟩:=zero_groups v s
  obtain ⟨a,b,c,d⟩:=equal_groups v s
  rw [z1,z2,z3,←a,←b,←c,←d]
  ring

theorem complement_knots (v s : ℝ) :
    knot v s 0+knot v s 4=1 ∧ knot v s 5+knot v s 6=1 ∧
    knot v s 7+knot v s 8=1 ∧ knot v s 9+knot v s 10=1 := by
  have ck (i j : Nat) (hi:i<11) (hj:j<11)
      (h : (addReading (clk i) (clk j)).eqCheck ⟨([1],[]),1⟩=true) :
      knot v s i+knot v s j=1 := by
    have ha := (clk_pos i hi).ne'
    have hb := (clk_pos j hj).ne'
    have hc : ((addReading (clk i) (clk j)).den:ℝ)≠0 := by
      change (((clk i).den*(clk j).den:Int):ℝ)≠0
      rw [Int.cast_mul];exact mul_ne_zero ha hb
    change (clk i).value v s+(clk j).value v s=1
    rw [←addReading_ev _ _ _ _ ha hb]
    exact (Reading.eqSound v s hc (by norm_num : ((1:Int):ℝ)≠0) h).trans (one_value _ _)
  exact ⟨ck 0 4 (by decide) (by decide) clockComplements.1,
    ck 5 6 (by decide) (by decide) clockComplements.2.1,
    ck 7 8 (by decide) (by decide) clockComplements.2.2.1,
    ck 9 10 (by decide) (by decide) clockComplements.2.2.2⟩

theorem first_moment (v s : ℝ) : b v s ⬝ᵥ (A v s *ᵥ 1)=1/2 := by
  have h := paired_sum v s (fun _=> (1:ℝ))
  simp only [mul_one,unit_mass] at h
  change ∑ i,b v s i*(A v s *ᵥ 1) i=1/2
  rw [paired_sum v s (fun x=>x)]
  obtain ⟨a,b,c,d⟩:=complement_knots v s
  rw [a,b,c,d]
  linarith only [h]

private theorem leaf_small (t : RKResearch.FiniteRootedTree) (ht : t.order.val≤1) : t=.leaf := by
  cases t with
  | leaf=>rfl
  | butcherProduct a b =>
    change a.order.val+b.order.val≤1 at ht
    have ha : 0<a.order.val := a.order.property
    have hb : 0<b.order.val := b.order.property
    omega

theorem ordinary_two (v s : ℝ) : RKResearch.HasOrder 2 (A v s) (b v s) := by
  intro t ht
  cases t with
  | leaf=>
    have he : (b v s ⬝ᵥ (1:Fin 21→ℝ))=1 := by
      simp only [dotProduct,Pi.one_apply,mul_one,unit_mass]
    simpa [RKResearch.FiniteRootedTree.factorial,RKResearch.Φ] using he
  | butcherProduct t u =>
    change t.order.val+u.order.val≤2 at ht
    have ht0 : 0<t.order.val := t.order.property
    have hu0 : 0<u.order.val := u.order.property
    obtain rfl:=leaf_small t (by omega)
    obtain rfl:=leaf_small u (by omega)
    norm_num [RKResearch.FiniteRootedTree.factorial,RKResearch.Φ,first_moment]

end ERK12Native.Physical
#print axioms ERK12Native.Physical.actual_clock
#print axioms ERK12Native.Physical.paired_sum
#print axioms ERK12Native.Physical.ordinary_two
