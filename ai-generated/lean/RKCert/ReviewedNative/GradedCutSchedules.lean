module

public import RKCert.ReviewedNative.GradedSingletonWordCovariance

@[expose] public section
namespace RKResearch.Certified.Graded.ShiftedWords
open RKResearch GradedPathHeight GradedPathHeight.Decorations
variable {K : Type*}

/-- A single mark table is indexed by graph height, regardless of which
side uses it. Its physical slot is that height on the earlier side
and that height minus one on the later side. -/
def lookup : List (ℕ×K)→ℕ→Option K
  | [],_ => none
  | (r,z)::ss,j => if j=r then some z else lookup ss j

def word (f : ℕ→Option K) : ℕ→ℕ→List (Option K)
  | _,0 => []
  | j,n+1 => f j::word f (j+1) n

@[simp] theorem word_length (f : ℕ→Option K) (j n : ℕ) : (word f j n).length=n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [word,List.length_cons,ih]

theorem word_split (f : ℕ→Option K) (j k n : ℕ) :
    word f j (k+n)=word f j k++word f (j+k) n := by
  induction k generalizing j with
  | zero => simp only [Nat.zero_add,Nat.add_zero,word,List.nil_append]
  | succ k ih =>
    rw [Nat.succ_add,word,ih,word,List.cons_append]
    rw [show j+1+k=j+(k+1) by omega]

theorem word_congr {f h : ℕ→Option K} {j n : ℕ} (eq : ∀ i,j≤i → i<j+n → f i=h i) :
    word f j n=word h j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [word,word,eq j (by omega) (by omega)]
    congr 1
    exact ih (fun i a b=>eq i (by omega) (by omega))

theorem lookup_none (ss : List (ℕ×K)) (i : ℕ) (miss : ∀ p∈ss,i≠p.1) : lookup ss i=none := by
  induction ss with
  | nil => rfl
  | cons p ss ih =>
    obtain ⟨k,z⟩ := p
    exact (ite_eq_right (miss (k,z) (List.mem_cons_self ..))).trans
      (ih (fun q m=>miss q (List.mem_cons_of_mem _ m)))

def markslots (early late : List (ℕ×K)) (i : ℕ) : Option K :=
  (lookup early i).or (lookup late (i+1))

def scaleRead [Field K] (H : ℕ) (g : K) (early late : List (ℕ×K)) : K :=
  (40320:K)*model ((word (markslots early late) 0 H).map (markCode g)) 1

def covariance [Field K] (H : ℕ) (g : K) (early late : List (ℕ×K)) : K :=
  scaleRead H g [] [] * scaleRead H g early late -
  scaleRead H g early [] * scaleRead H g [] late

/-- A scheduled seven-slot word decomposes as its two selected checks.
There is no subtraction of natural indices for later marks. -/
theorem read_split {early late : List (ℕ×K)} {k H : ℕ} (hk : k≤H)
    (left : ∀ p∈early,p.1<k) (right : ∀ p∈late,k<p.1) :
    word (markslots early late) 0 H=
      word (lookup early) 0 k++word (fun i=>lookup late (i+1)) k (H-k) := by
  calc
    word (markslots early late) 0 H=word (markslots early late) 0 (k+(H-k)) :=
      congrArg (word (markslots early late) 0) (by omega)
    _=word (markslots early late) 0 k++word (markslots early late) k (H-k) := by
      simpa only [Nat.zero_add] using word_split (markslots early late) 0 k (H-k)
    _=_ := by
      congr 1
      · apply word_congr
        intro i _ up
        have z := lookup_none late (i+1) (fun p mem=>by have := right p mem;omega)
        simp only [markslots,z,Option.or_none]
      · apply word_congr
        intro i lo _
        have z := lookup_none early i (fun p mem=>by have := left p mem;omega)
        simp only [markslots,z,Option.none_or]

variable {I : Type*} [Field K] {N : Matrix I I K} {b : I→K} {H : ℕ} (D : Profile N b H) (c : I→K)

def Honest (xs : List (ℕ×K)) := ∀ p∈xs,∀ i,D.active i → D.level i=p.1 → c i=p.2

theorem matches_lookup (xs : List (ℕ×K)) (honest : Honest D c xs) (r : ℕ) :
    Match D c r (lookup xs r) := by
  induction xs with
  | nil => trivial
  | cons p xs ih =>
    obtain ⟨k,z⟩ := p
    unfold lookup
    split
    · rename_i eq
      subst r
      exact honest (k,z) (List.mem_cons_self ..)
    · exact ih (fun q m=>honest q (List.mem_cons_of_mem _ m))

theorem scan_matches (f : ℕ→Option K) (j n shift : ℕ)
    (tags : ∀ i,j≤i → i<j+n → Match D c (i+shift) (f i)) :
    Aligned D c shift j (word f j n) := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih =>
    exact ⟨tags j (by omega) (by omega),
      ih (j+1) (fun i lo up=>tags i (by omega) (by omega))⟩

end RKResearch.Certified.Graded.ShiftedWords
