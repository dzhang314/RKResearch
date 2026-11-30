module

public import ERK13CoverData

@[expose] public section

namespace ERK13Cover
set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev Vec := Fin 15 → Nat
def getRow (rows : Array (Array Nat)) (i : Nat) : Vec := fun j => (rows[i]!)[j.val]!
def A (i : Fin 15) : Vec := fun j => if j.val<i.val then (aRows[i.val]!)[j.val]! else 0
def b : Vec := fun i => bRow[i.val]!
def V (i : Nat) : Vec := getRow (vBucket (i/16)) (i%16)
def W (i : Nat) : Vec := getRow (wBucket (i/16)) (i%16)
def grade (i : Nat) := grades[i]!
def cut (n : Nat) := cuts[n]!
def childID (i j : Nat) := (joins[i]!)[j]!
def dot (v w : Vec) := ((List.finRange 15).map (fun i => v i * w i)).sum
def edge (n : Nat) (v : Vec) : Vec := fun j => (n*dot (A j) v)%13
def prodv (v w : Vec) : Vec := fun j => (v j*w j)%13

/- A graft attaches the entire right tree as a child of the left root.
Every finite rooted tree is obtained this way, with arbitrary order of siblings. -/
inductive Term where
  | leaf
  | graft (s t : Term)

def size : Term → Nat
  | .leaf => 1
  | .graft s t => size s + size t

def profile : Term → Vec
  | .leaf => fun _ => 1
  | .graft s t => prodv (profile s) (edge (size t) (profile t))

def weighted (t : Term) := (size t * dot b (profile t))%13
def bush : Nat → Term
  | 0 => .leaf
  | n+1 => .graft (bush n) .leaf

theorem positive (t : Term) : 0<size t := by
  induction t with
  | leaf => decide
  | graft s t hs ht => simp only [size]; omega

def gradeOK (i : Nat) := (List.range 11).all fun n => decide (grade i ≤ n → i < cut n)
def joinPoint (i j : Nat) := decide (childID i j < Count) &&
  (decide (grade (childID i j) = grade i + grade j) &&
  (List.finRange 15).all fun k => decide (V (childID i j) k = prodv (V i) (W j) k))
def block (f : Nat → Bool) (a n : Nat) := (List.range' a n).all f
def joinOK (i : Nat) := block (joinPoint i) 0 (cut (10-grade i))
def actOK (i : Nat) := (List.finRange 15).all fun k => decide (W i k=edge (grade i) (V i) k)
def payOK (i : Nat) := decide ((grade i*dot b (V i))%13=1)

theorem glue {f : Nat → Bool} {a m n : Nat} (h₀ : block f a m = true)
    (h₁ : block f (a+m) n = true) : block f a (m+n) = true := by
  unfold block at *
  simp only [←List.range'_append_1,List.all_append,h₀,h₁,Bool.and_self]

theorem useBlock {f : Nat → Bool} {n i : Nat} (hb : block f 0 n=true) (hi : i<n) : f i=true := by
  apply List.all_eq_true.mp hb
  exact List.mem_range'.mpr ⟨i,hi,by omega⟩

theorem addOne {f : Nat → Bool} {i : Nat} (h : f i = true) : block f i 1=true := by
  simpa [block] using h

structure Receipts : Prop where
  grade : block gradeOK 0 Count = true
  join : block joinOK 0 ActCount = true
  act : block actOK 0 ActCount = true
  pay : block payOK 0 Count = true

private theorem grade_lt (r : Receipts) {i n : Nat} (hi : i<Count) (hn : n<11)
    (h : grade i≤n) : i<cut n :=
  of_decide_eq_true (List.all_eq_true.mp (useBlock r.grade hi) n (List.mem_range.mpr hn)) h

private theorem cut9 : cut 9=ActCount := by decide +kernel

private theorem closed (r : Receipts) {i j : Nat} (hi : i<Count) (hj : j<Count)
    (h : grade i+grade j≤10) (pi : 0<grade i) (pj : 0<grade j) :
    childID i j<Count ∧ grade (childID i j)=grade i+grade j ∧
        V (childID i j)=prodv (V i) (edge (grade j) (V j)) := by
  have hia : i<ActCount := by rw [←cut9]; exact grade_lt r hi (by decide) (by omega)
  have hja : j<ActCount := by rw [←cut9]; exact grade_lt r hj (by decide) (by omega)
  have hji : joinOK i=true := useBlock (f:=joinOK) r.join hia
  change block (joinPoint i) 0 (cut (10-grade i))=true at hji
  have hpoint := useBlock (f:=joinPoint i) hji
    (grade_lt r hj (n:=10-grade i) (by omega) (by omega))
  obtain ⟨hc,ha⟩ := Bool.and_eq_true_iff.mp hpoint
  obtain ⟨hg,hv⟩ := Bool.and_eq_true_iff.mp ha
  have he : W j = edge (grade j) (V j) := by
    funext k
    exact of_decide_eq_true (List.all_eq_true.mp (useBlock r.act hja) k (List.mem_finRange k))
  refine ⟨of_decide_eq_true hc,of_decide_eq_true hg,?_⟩
  rw [←he]
  funext k
  exact of_decide_eq_true (List.all_eq_true.mp hv k (List.mem_finRange k))

private theorem leaf_profile : V 0=fun _ => 1 := by
  have h : (List.finRange 15).all (fun j => decide (V 0 j=1))=true := by decide +kernel
  funext j
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j))

theorem cover (r : Receipts) (t : Term) (ht : size t≤10) :
    ∃ i, i<Count ∧ grade i=size t ∧ V i=profile t := by
  induction t with
  | leaf => exact ⟨0,by decide,by decide +kernel,leaf_profile⟩
  | graft s t hs hq =>
    change size s+size t≤10 at ht
    obtain ⟨i,hi,gi,vi⟩ := hs (by omega)
    obtain ⟨j,hj,gj,vj⟩ := hq (by omega)
    obtain ⟨hz,gz,vz⟩ := closed r hi hj (by omega) (gi.symm ▸ positive s) (gj.symm ▸ positive t)
    exact ⟨_,hz,by simpa only [size,gi,gj] using gz,by simpa only [profile,vi,vj,gj] using vz⟩

theorem order_through_ten (r : Receipts) (t : Term) (ht : size t≤10) : weighted t=1 := by
  obtain ⟨i,hi,gi,vi⟩ := cover r t ht
  simpa only [weighted,←vi,←gi] using of_decide_eq_true (useBlock r.pay hi)

theorem strictly_explicit (i j : Fin 15) (h : i.val≤j.val) : A i j=0 := by simp [A,Nat.not_lt.mpr h]
theorem eleven_bush_size : size (bush 10)=11 := by decide +kernel
theorem eleven_bush_value : weighted (bush 10)=4 := by decide +kernel
end ERK13Cover

