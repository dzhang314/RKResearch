module

/-!
Finite arithmetic for the compensated terminal obstruction at 17.
The analytic transfer from a paid scalar/low reverse tableau uses the
actual support and chronology argument in the companion proof.
-/@[expose] public section
namespace RKResearch.Certified.DIRK12CompensatedTerminal
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def invs : List Int := [0,1,9,6,13,7,3,5,15,2,12,14,10,4,11,8,16]
def frac (a b : Int) : Int := (a * invs[(b%17).toNat]!)%17
def mulRoot (z : List Int) (x : Int) : List Int :=
  List.zipWith (fun a b => (a+b)%17) ((z.map ((-x)*·))++[0]) (0::z)
def nodal (z : List Int) : List Int := z.foldl mulRoot [1]
def integ (f : List Int) (k : Nat := 0) : Int :=
  ((f.zip (List.range f.length)).foldl
    (fun s p => s+frac p.1 (Int.ofNat (p.2+k+1))) 0)%17
def cardinal (xs : List Int) (x : Int) : List Int :=
  let r := xs.filter (· != x)
  let d := r.foldl (fun z y => (z*(x-y))%17) 1
  (nodal r).map (fun a => frac a d)
def weight (xs : List Int) (x : Int) : Int := integ (cardinal xs x)
def dot (v w : List Int) : Int :=
  ((v.zip w).foldl (fun s a => s+a.1*a.2) 0)%17

def remainder : List Int := [2,3,13,9,12,15,10]
def base : List Int := [0,1,2,3,13,9,12,15,10]
def outside : List Int := [4,5,6,7,8,11,14,16]
def ordered : List (Int × Int) := [(4,6),(6,4),(8,16),(16,8)]
def targets : List (List Int) :=
  [[1,15,7,1,9,15,2],[16,2,10,16,8,2,15],[12,10,16,12,6,10,7],[5,7,1,5,11,7,10]]

def trial1 (i : Nat) : Prop :=
  let r := nodal (base++[outside[i]!])
  ¬ (integ r = 0 ∧ integ r 1 = 0)
instance (i : Nat) : Decidable (trial1 i) := by
  unfold trial1
  infer_instance
theorem no_single_label : ∀ i : Fin 8, trial1 i.val := by decide

def trial2 (i j : Nat) : Prop :=
  let (x,y) := (outside[i]!,outside[j]!)
  (integ (nodal (base++[x,y])) = 0) ↔ ((x=4 ∧ y=6) ∨ (x=8 ∧ y=16))
instance (i j : Nat) : Decidable (trial2 i j) := by
  unfold trial2
  infer_instance
theorem only_two_pairs : ∀ (i j : Fin 8), i.val < j.val → trial2 i.val j.val := by decide

def detN : Nat → List (List Int) → Int
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, r::ms =>
      ((r.zip (List.range r.length)).foldl
        (fun t q => t+(if q.2%2=0 then q.1 else -q.1)*
          detN n (ms.map (fun s => s.take q.2++s.drop (q.2+1)))) 0)%17

def Wj (w : Int → Int) (x : Int) (j : Nat) : Int :=
  (w x*(1-x)^j)%17
def cof (ps : List Int) (x : Int) : Int :=
  frac 1 (x*((ps.filter (·!=x)).foldl (fun s y => s*(x-y)%17) 1))
def rowRatios (w G : Int → Int) (u : Int) (rs : List Int) : Int × Int :=
  let input := rs.map (fun a => 1-a)
  let tar := [Wj w u 1,frac (Wj w u 2) 2,(frac (Wj w u 3) 3+G u)%17]
  let k := rs.map (fun a => frac (dot (cardinal input (1-a)) (tar.take rs.length)) (w a))
  let J := (dot k (rs.map (fun a=>Wj w a 3))-frac (Wj w u 4) 4)%17
  let H := dot k (rs.map G)
  (frac J (G u),frac H (G u))

def certificate (i j : Nat) : Int :=
  let (b,c) := ordered[i]!
  let d := remainder[j]!
  let ps := remainder++[b,c]
  let w := weight (base++[b,c])
  let s := frac (Wj w b 3) (6*cof ps b)
  let G := fun x => if x=1 then 0 else (s*cof ps x)%17
  let e := rowRatios w G b [1,b]
  let f := rowRatios w G c [1,b,c]
  let t := frac (d-b) (c-b)
  let J := G d*((1-t)*e.1+t*f.1)%17
  let H := G d*((1-t)*e.2+t*f.2)%17
  let inp := [1,b,c,d]
  let rs := [Wj w d 1,frac (Wj w d 2) 2,(frac (Wj w d 3) 3+G d)%17,
             (frac (Wj w d 4) 4+J)%17]
  let mat := (List.range 4).map (fun j => (inp.map (fun x => Wj w x j))++[rs[j]!])
  detN 5 (mat++[(inp.map G)++[H]])

theorem exact_table : ∀ (i : Fin 4) (j : Fin 7),
    certificate i.val j.val = (targets[i.val]!)[j.val]! := by decide

end RKResearch.Certified.DIRK12CompensatedTerminal
#print axioms RKResearch.Certified.DIRK12CompensatedTerminal.no_single_label
#print axioms RKResearch.Certified.DIRK12CompensatedTerminal.only_two_pairs
#print axioms RKResearch.Certified.DIRK12CompensatedTerminal.exact_table
