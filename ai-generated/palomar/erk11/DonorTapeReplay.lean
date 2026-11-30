module

public import DonorTapeCode
public import DonorSolve
public import DonorResidualPhysical

@[expose] public section

namespace ERKPhysical.Donor
open Cards ClockMesh Finset ERK11PrefixRank ERK11DonorSolve
set_option maxHeartbeats 0
set_option maxRecDepth 130000

noncomputable def tInv (t : Tape) (k : Nat) := v (t.reciprocal[k]!)
noncomputable def tSol (t : Tape) (i : Nat) := v (t.solution[i]!)
noncomputable def tFrame (t : Tape) (k i j : Nat) : ℝ :=
  if i < t.width ∧ j ≤ t.width then v (t.cell k i j) else 0

private theorem series_range (n : Nat) (f : Nat→ℝ) :
    sumN n f=∑ j∈range n,f j := by
  induction n with
  | zero=>simp [sumN]
  | succ n ih=>rw [sumN,ih,Finset.sum_range_succ]

private theorem knownForward (t : Tape) (k i j : Nat) :
    Represents (rawStepRef t k i j)
      (rawStep (fun a b=>v (t.cell k a b)) k (tInv t k) i j) := by
  by_cases hc : k < i∧k < j
  · simp only [rawStepRef,rawStep,if_pos hc]
    exact subRep (immediate _) (mul_rep (mul_rep (immediate _) (immediate _)) (immediate _))
  · simp only [rawStepRef,rawStep,if_neg hc]
    exact immediate _

private theorem actualForward (t : Tape) (hf : forwardOK t=true) (k : Nat) (hk:k < t.width) :
    tFrame t (k+1)=rawStep (tFrame t k) k (tInv t k) := by
  funext i j
  by_cases hi : i < t.width
  · by_cases hj:j ≤ t.width
    · have hk' : k ≤ t.width := by omega
      have code := _root_.of_decide_eq_true
        (memberTrue (memberTrue (memberTrue hf hk) hi) (by omega : j < t.width+1))
      have sem := knownForward t k i j _ code
      by_cases move : k < i∧k < j
      · simpa only [tFrame,rawStep,if_pos move,
          if_pos (And.intro hi hj),if_pos (And.intro hi hk'),
          if_pos (And.intro hk hj)] using sem
      · simpa only [tFrame,rawStep,if_neg move,if_pos (And.intro hi hj)] using sem
    · have z0 (r : Nat) : tFrame t r i j=0 := by simp [tFrame,hj]
      have x0 : tFrame t k k j=0 := by simp [tFrame,hj]
      rw [z0 (k+1),rawStep,z0 k,x0,mul_zero,sub_zero]
      simp
  · have y0 (r a : Nat) : tFrame t r i a=0 := by simp [tFrame,hi]
    rw [y0 (k+1),rawStep,y0 k j,y0 k k,zero_mul,zero_mul,sub_zero]
    simp

theorem stored_raw_trace (t : Tape) (hf : forwardOK t=true) (k : Nat) (hk:k ≤ t.width) :
    tFrame t k=rawElim (tFrame t 0) (tInv t) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [actualForward t hf k (by omega),rawElim,←ih (by omega)]

private theorem truePivot (t : Tape) (hp : pivotOK t=true) (k : Nat) (hk:k < t.width) :
    tFrame t k k k*tInv t k=1 := by
  have h := memberTrue hp hk
  have g : noZero (t.cell k k k)=true ∧
      decide (arRef.inv (some (t.cell k k k))=some (t.reciprocal[k]!))=true :=
    by simpa only [Bool.and_eq_true] using h
  have d := (inv_rep (immediate (t.cell k k k))) _ (_root_.of_decide_eq_true g.2)
  have u : tInv t k=(v (t.cell k k k))⁻¹ := d
  rw [tFrame,if_pos (And.intro hk (Nat.le_of_lt hk)),u]
  exact mul_inv_cancel₀ (nz_sound g.1)

private theorem mapR (ns : List Nat) (f : Nat→Ref) (g : Nat→ℝ)
    (h : ∀ k∈ns,Represents (f k) (g k)) : RList (ns.map f) (ns.map g) := by
  induction ns with
  | nil=>exact .nil
  | cons a ns ih=>exact .cons (h a (by simp)) (ih (fun k hk=>h k (by simp [hk])))

private theorem accumR {a : Ref} {b : ℝ} {ls : List Ref} {rs : List ℝ}
    (h : Represents a b) (r : RList ls rs) :
    Represents (accum arRef a ls) (accum arReal b rs) := by
  induction r generalizing a b with
  | nil=>exact h
  | cons hv _ ih=>exact ih (add_rep h hv)

private theorem accum_sum (s : ℝ) (ls : List ℝ) : accum arReal s ls=s+ls.sum := by
  induction ls generalizing s with
  | nil=>simp [accum]
  | cons a ls ih=>
    change accum arReal (s+a) ls=s+(a+ls.sum)
    rw [ih,add_assoc]

private theorem listRangeSum (n : Nat) (f : Nat→ℝ) :
    ((List.range n).map f).sum=∑ i∈range n,f i := by
  have h : (List.range n).toFinset=range n := by ext j; simp
  simpa only [h] using (List.sum_toFinset f (List.nodup_range (n:=n))).symm

private theorem upperSuffix (t : Tape) (i : Nat) (hi:i < t.width) :
    aboveRead t.width (tFrame t t.width) (tSol t) i=
      ∑ d∈range (t.width-(i+1)),v (t.cell t.width i (i+1+d))*tSol t (i+1+d) := by
  let n := t.width
  let f (j : Nat) := if i < j then tFrame t n i j*tSol t j else 0
  change sumN n f=_
  rw [series_range]
  have e : i+1+(n-(i+1))=n := Nat.add_sub_of_le (by omega)
  have hsplit : (∑ j∈range n,f j)=(∑ j∈range (i+1),f j)+∑ d∈range (n-(i+1)),f (i+1+d) := by
    rw [←sum_range_add,e]
  rw [hsplit,Finset.sum_eq_zero (fun k hk=>by
    have hh:=mem_range.mp hk
    have hn:¬(i < k) := by omega
    simp [f,hn]),zero_add]
  apply Finset.sum_congr rfl
  intro d hd
  have hz := mem_range.mp hd
  have h13 : i+1+d ≤ t.width := by change i+1+d ≤ n; omega
  have hUp : i < i+1+d := by omega
  simp [f,tFrame,hi,h13,hUp,n]

private theorem trueBack (t : Tape) (hb : backOK t=true) (i : Nat) (hi:i < t.width) :
    tSol t i=(tFrame t t.width i t.width-aboveRead t.width (tFrame t t.width) (tSol t) i)*tInv t i := by
  let n := t.width
  have hz : Represents (some zeroAddr) (0:ℝ) := by
    have h : v zeroAddr=0 := zero_V
    rw [←h]
    exact immediate _
  have words :
      RList ((List.range (n-(i+1))).map fun d=>
        arRef.mul (some (t.cell n i (i+1+d))) (some (t.solution[i+1+d]!)))
      ((List.range (n-(i+1))).map fun d=>v (t.cell n i (i+1+d))*tSol t (i+1+d)) :=
    mapR _ _ _ (fun j _=>mul_rep (immediate _) (immediate _))
  have read := accumR hz words
  rw [accum_sum,zero_add,listRangeSum,←upperSuffix t i hi] at read
  have full := mul_rep (subRep (immediate (t.cell n i n)) read) (immediate (t.reciprocal[i]!))
  have code := _root_.of_decide_eq_true (memberTrue hb hi)
  have sem := full _ code
  rw [tFrame,if_pos (And.intro hi (Nat.le_refl _))]
  exact sem

/-- An actual real augmented tape solves its literal original system;
finite frame clipping kills only storage outside the solved subproblem. -/
theorem storedAugmentedSolves (t : Tape)
    (hP : pivotOK t=true) (hF : forwardOK t=true) (hB : backOK t=true) :
    solves t.width (tFrame t 0) (tSol t) := by
  apply literal_donor_solve t.width (tFrame t 0) (tInv t) (tSol t)
  · intro i hi
    rw [←stored_raw_trace t hF i (Nat.le_of_lt hi)]
    exact truePivot t hP i hi
  · intro i hi
    rw [←stored_raw_trace t hF _ (Nat.le_refl _)]
    exact trueBack t hB i hi

#print axioms stored_raw_trace
#print axioms storedAugmentedSolves
end ERKPhysical.Donor
