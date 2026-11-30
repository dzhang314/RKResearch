module

public import PrefixSnapshots
public import PrefixRankAlgebra
public import Tableau
public import IntervalSound

@[expose] public section

namespace ERKPhysical.PrefixRank
open ERKShort ERKEndpoint ERK11PrefixRank
set_option maxRecDepth 180000
set_option maxHeartbeats 1200000

noncomputable def coeffRead (i j : Nat) : ℝ := v (af i j)
noncomputable def numeric : Tree→Nat→ℝ
  | .leaf,_ => 1
  | .graft t s,i => numeric t i * ((s.order:ℝ)*sumN i (fun j=>coeffRead i j*numeric s j))

private theorem readMap {α β : Type} [Inhabited α] [Inhabited β]
    (f : α→β) (a : Array α) (i : Nat) (hi : i<a.size) :
    (a.map f)[i]! = f (a[i]!) := by
  have hm : i<(a.map f).size := by simpa using hi
  rw [getElem!_pos (a.map f) i hm,Array.getElem_map,getElem!_pos a i hi]

private theorem readRange {β : Type} [Inhabited β] (f : Nat→β)
    (i : Nat) (hi : i<8) : ((Array.range 8).map f)[i]! = f i := by
  have h : i<(Array.range 8).size := by simpa using hi
  rw [readMap f _ i h,getElem!_pos (Array.range 8) i h,Array.getElem_range]

private theorem aBound (i j : Nat) (hi : i<8) (hj : j < i) :
    (aBox i j).bound (coeffRead i j) := by
  unfold aBox coeffRead af
  simp only [if_pos hj]
  have h1 := (List.all_eq_true.mp firstEightAddressBounds) i (List.mem_range.mpr hi)
  have h2 := (List.all_eq_true.mp h1) j (List.mem_range.mpr hj)
  exact all_material_bounds _ (_root_.of_decide_eq_true h2)

private theorem zero_bound : zeroB.bound (0:ℝ) := by simp [zeroB,Box.point,Box.bound]
private theorem one_bound : oneB.bound (1:ℝ) := by simp [oneB,Box.point,Box.bound]

private theorem fold_range_succ {α : Type} (f : α→Nat→α) (a : α) (n : Nat) :
    (List.range (n+1)).foldl f a=f ((List.range n).foldl f a) n := by
  rw [List.range_succ,List.foldl_append]
  rfl

private theorem advFold (xs : Array Box) (rs : Nat→ℝ)
    (i : Nat) (hi : i<8) (hb : ∀ j<8,(xs[j]!).bound (rs j))
    (n : Nat) (hn : n ≤ i) :
    ((List.range n).foldl (fun b j=>b.add ((aBox i j).mul xs[j]!)) zeroB).bound
      (sumN n (fun j=>coeffRead i j*rs j)) := by
  induction n with
  | zero=>exact zero_bound
  | succ n ih =>
    have lt : n < i := Nat.lt_of_succ_le hn
    have lt8 : n < 8 := Nat.lt_trans lt hi
    have hPrev := ih (Nat.le_of_lt lt)
    have hTerm := Box.bound_mul (aBound i n hi lt) (hb n lt8)
    rw [fold_range_succ,sumN]
    exact Box.bound_add hPrev hTerm

theorem numeric_bound (t : Tree) (i : Nat) (hi : i<8) :
    (ct t)[i]!.bound (numeric t i) := by
  induction t generalizing i with
  | leaf =>
    have ht : i<(Array.replicate 8 oneB).size := by simpa using hi
    rw [ct,numeric,getElem!_pos (Array.replicate 8 oneB) i ht,Array.getElem_replicate]
    exact one_bound
  | graft a b ihA ihB =>
    rw [ct,numeric,readRange _ i hi]
    have hs : (Box.literal (b.order:Int) 1).bound (b.order:ℝ) := by
      simpa using Box.bound_rat (b.order:Int) 1 (by decide)
    exact Box.bound_mul (ihA i hi)
      (Box.bound_mul hs (advFold (ct b) (numeric b) i hi ihB i (Nat.le_refl i)))

instance : Inhabited Tree := ⟨.leaf⟩

noncomputable def sampleReal (i j : Nat) : ℝ := numeric (samples[i]!) j

def matrixBound (b : Mat) (a : Nat→Nat→ℝ) : Prop :=
   ∀ i<8,∀ j<8,((b[i]!)[j]!).bound (a i j)

private theorem initialBound : matrixBound initial sampleReal := by
  intro i hi j hj
  unfold initial sampleReal
  rw [readMap ct samples i (by simpa [samples] using hi)]
  exact numeric_bound _ j hj

/-- The original real row operation and the literal bounded step agree on
their output. Earlier known-zero columns are kept; the current pivot
column is cleared exactly, not replaced by a falsely small nonzero box. -/
theorem bounded_step (k : Nat) (hk : k<8)
    (b q : Mat) (a : Nat→Nat→ℝ) (p : Box)
    (hb : matrixBound b a) (hzero : below 8 k a)
    (hstep : eliminationStep b k=some (p,q)) :
    a k k≠0 ∧ matrixBound q (step a k (a k k)⁻¹) := by

  let pivot := ((b[k]!)[k]!)
  let shift (bi : Box) : Mat := (Array.range 8).map fun i =>
    if i ≤ k then b[i]! else
      let scale := ((b[i]!)[k]!).mul bi
      (Array.range 8).map fun j =>
        if j < k then (b[i]!)[j]! else if j=k then zeroB
        else ((b[i]!)[j]!).sub (scale.mul ((b[k]!)[j]!))
  change (pivot.inv?).bind (fun bi=>some (pivot,shift bi))=some (p,q) at hstep
  cases hv : pivot.inv? with
  | none =>
    rw [hv] at hstep
    cases hstep
  | some bi =>
    have hbi : ((b[k]!)[k]!).inv?=some bi := hv
    have invB := Box.bound_inv (hb k hk k hk) hbi
    refine ⟨invB.1,?_⟩
    rw [hv,Option.bind_some] at hstep
    have eq : shift bi=q := congrArg Prod.snd (Option.some.inj hstep)
    rw [←eq]
    unfold shift
    intro i hi j hj
    rw [readRange _ i hi]
    by_cases ik : i≤k
    · simp only [if_pos ik,step]
      exact hb i hi j hj
    · simp only [if_neg ik,readRange _ j hj,step]
      by_cases jk : j<k
      · rw [if_pos jk,hzero k hk j jk jk]
        simpa using hb i hi j hj
      · rw [if_neg jk]
        by_cases ej : j=k
        · subst j
          rw [if_pos rfl]
          have rp : a i k-(a i k*(a k k)⁻¹)*a k k=0 := by
            field_simp [invB.1] <;> ring
          rw [rp]
          exact zero_bound
        · rw [if_neg ej]
          simpa [Box.sub,sub_eq_add_neg] using
            Box.bound_add (hb i hi j hj)
              (Box.bound_neg (Box.bound_mul (Box.bound_mul (hb i hi k hk) invB.2)
                (hb k hk j hj)))

private theorem next_snapshot (k : Nat) (a b : Mat)
    (ha : snapshot k=some a) (hb : snapshot (k+1)=some b) :
    ∃ p,eliminationStep a k=some (p,b) := by
  change (snapshot k).bind (fun d=>(eliminationStep d k).bind (fun d=>some d.2))=some b at hb
  rw [ha,Option.bind_some] at hb
  cases h : eliminationStep a k with
  | none =>
    rw [h] at hb
    cases hb
  | some val =>
    obtain ⟨p,q⟩:=val
    rw [h,Option.bind_some] at hb
    have hb' : q=b := Option.some.inj hb
    exact ⟨p,by rw [←hb']⟩

noncomputable def realStage : Nat→(Nat→Nat→ℝ)
  | 0=>sampleReal
  | k+1=>step (realStage k) k (realStage k k k)⁻¹

theorem stageSound (k : Nat) (hk : k≤8) (b : Mat) (eq : snapshot k=some b) :
    matrixBound b (realStage k) ∧ below 8 k (realStage k) := by
  induction k generalizing b with
  | zero =>
    change some initial=some b at eq
    have h := Option.some.inj eq
    subst b
    refine ⟨initialBound,?_⟩
    intro i hi j hj
    omega
  | succ k ih =>
    obtain ⟨a,ha⟩:=snapshot_exists k (by omega)
    obtain ⟨hb,hz⟩:=ih (by omega) a ha
    obtain ⟨p,eqP⟩:=next_snapshot k a b ha eq
    have h := bounded_step k (by omega) a b (realStage k) p hb hz eqP
    refine ⟨h.2,?_⟩
    exact step_below 8 k (realStage k k k)⁻¹ (realStage k) hz
      (mul_inv_cancel₀ h.1)

private theorem realPivot (k : Nat) (hk : k<8) : realStage k k k≠0 := by
  obtain ⟨a,ha⟩:=snapshot_exists k (by omega)
  obtain ⟨b,hb⟩:=snapshot_exists (k+1) (by omega)
  obtain ⟨ab,z⟩:=stageSound k (by omega) a ha
  obtain ⟨p,eqP⟩:=next_snapshot k a b ha hb
  exact (bounded_step k hk a b (realStage k) p ab z eqP).1

noncomputable def pivotInv (k : Nat) := (realStage k k k)⁻¹

private theorem realEliminated (k : Nat) :
    eliminated sampleReal pivotInv k=realStage k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change step (eliminated sampleReal pivotInv k) k (pivotInv k)=
      step (realStage k) k (pivotInv k)
    rw [ih]

/-- The actual numerical sample matrix annihilates only the zero covector.
The following reviewed-profile adapter identifies these samples with the
project's complete rooted tree API. -/
theorem literalNumericSampleKernel (z : Nat→ℝ) (h : kernel 8 sampleReal z) :
    ∀ j<8,z j=0 := by
  apply gaussian_kernel_zero 8 sampleReal pivotInv z _ h
  intro k hk
  rw [realEliminated]
  exact mul_inv_cancel₀ (realPivot k hk)

#print axioms numeric_bound
#print axioms literalNumericSampleKernel

end ERKPhysical.PrefixRank

