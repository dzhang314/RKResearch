module

public import RefHints

@[expose] public section
namespace ERKPhysical
def qr (o : Nat) := qc o (left o)
def litP (o : Nat) := kind o=0 ∧ 0<(qr o).2
def numsOK (k : Nat) (o a b : Int × Nat) : Prop :=
  match k with
  | 2=>o.1*a.2*b.2=(a.1*b.2+b.1*a.2)*o.2
  | 3=>o.1*a.2= -a.1*o.2
  | 4=>o.1*a.2*b.2=a.1*b.1*o.2
  | 5=>a.1≠0 ∧ o.1*a.1=(a.2:Int)*o.2
  | _=>False
instance (k : Nat) (o a b : Int × Nat) : Decidable (numsOK k o a b) := by unfold numsOK;split <;> infer_instance
instance (i : Nat) : Decidable (litP i) := by unfold litP;infer_instance
def ratGate (k o a b : Nat) := decide (litP o ∧ litP a ∧ (k=3 ∨ k=5 ∨ litP b) ∧ numsOK k (qr o) (qr a) (qr b))
def accept (k o a b : Nat) : Bool := (match k with
  | 2=>addOK o a b
  | 3=>negOK o a
  | 4=>mulOK o a b
  | 5=>invOK o a
  | _=>false) || ratGate k o a b
def pick (f : Nat→Bool) : List Nat→Option Nat
  | []=>none
  | a::xs=>if f a then some a else pick f xs
theorem pick_ok {f : Nat→Bool} {xs : List Nat} {r : Nat} (h : pick f xs=some r) : f r=true := by
  induction xs with
  | nil=>simp [pick] at h
  | cons a xs ih=>
    by_cases ha:f a=true
    · have hr : a=r := by simpa [pick,ha] using h
      exact hr ▸ ha
    · exact ih (by simpa [pick,ha] using h)
def options (k a b : Nat) : List Nat :=
  let cid:=if k=2 || k=4 then bucketId k (min a b) (max a b) else bucketId k a 0
  let start:=edge cid;let stop:=edge (cid+1)
  let first:=if k=2 then (if a=zeroId then [b] else if b=zeroId then [a] else [])
    else if k=4 then (if a=zeroId || b=zeroId then [zeroId] else if a=oneId then [b] else if b=oneId then [a] else [])
    else if k=3 && kind a=3 then [left a] else []
  first++(List.range (stop-start)).map (fun j=>entry (start+j))
abbrev Ref := Option Nat
def getOp (k : Nat) (x y : Ref) : Ref := do
  let a←x;let b←y
  pick (fun o=>accept k o a b) (options k a b)
def matchesQ (i : Nat) (n : Int) (d : Nat) := decide (litP i ∧ 0<d ∧ (qr i).1*d=n*(qr i).2)
def getQ (n : Int) (d : Nat) := pick (fun i=>matchesQ i n d) constIds
structure Arithmetic (V : Type) where
  lit : Int→Nat→V
  add : V→V→V
  neg : V→V
  mul : V→V→V
  inv : V→V
def arRef : Arithmetic Ref := ⟨getQ,getOp 2,fun a=>getOp 3 a a,getOp 4,fun a=>getOp 5 a a⟩
end ERKPhysical
