module

public import Init

/-!
Portable split-prime arithmetic replay. The scalar clock/primitive
matrix is checked by kernel reduction. Larger finite chronological
checks are executable guards. This is not a native tableau theorem.
-/

@[expose] public section
namespace ERK12FiveHeadExit

abbrev Poly := List Int
abbrev Row := List Int
abbrev Mat := List Row
def p : Int := 181
def c (u : Int) : Int := u % p
@[noinline] def ni (u : Nat) : Int := .ofNat u

def en {α : Type} (d : α) (a : List α) (j : Nat) : α := a[j]?.getD d

@[noinline] def hasN (i : Nat) : List Nat → Bool
  | [] => false
  | j::js => i == j || hasN i js

def cat {α : Type} : List α → List α → List α
  | [], bs => bs
  | a::as, bs => a::cat as bs

def cats {α : Type} : List (List α) → List α
  | [] => []
  | a::as => cat a (cats as)

def ipw : Nat → Nat → Int → Int
  | 0, _, _ => 1
  | k+1, n, x =>
    if n == 0 then 1 else
      let z := ipw k (n/2) (c (x*x))
      if n%2 == 0 then z else c (x*z)

def pow (x : Int) (n : Nat) : Int := ipw 12 n x
def inv (x : Int) : Int := pow x 179

def pn (f : Poly) : Poly :=
  ((f.map c).reverse.dropWhile (fun u => u == 0)).reverse

def scaleRaw (x : Int) : Poly → Poly
  | [] => []
  | u::us => (x*u)::scaleRaw x us

def ps (x : Int) (f : Poly) : Poly := pn (scaleRaw x f)

def pa (f g : Poly) : Poly :=
  pn ((List.range (max f.length g.length)).map fun j => en 0 f j + en 0 g j)

def pm (f g : Poly) : Poly :=
  (List.range f.length).foldl (fun acc j =>
     pa acc (cat (List.replicate j 0) (ps (en 0 f j) g))) []

def pp (a : List Poly) : Poly := a.foldl pm [1]

def prem (f g : Poly) : Poly :=
  let z := inv (en 0 g (g.length-1))
  (List.range f.length).foldl (fun u _ =>
     if g.isEmpty || u.length < g.length then u else
       pa u (cat (List.replicate (u.length-g.length) 0)
         (ps (-(en 0 u (u.length-1))*z) g))) f

def gcdLoop : Nat → Poly → Poly → Poly
  | 0, a, _ => a
  | t+1, a, b =>
    if b.isEmpty then
       if a.isEmpty then [] else ps (inv (en 0 a (a.length-1))) a
    else gcdLoop t b (prem a b)

def gcd (a b : Poly) : Poly := gcdLoop 8 a b

def Xs : List Int := [52,81,91,101,130]
def ids : List Nat := [0,1,2,3,4]
def x (i : Nat) : Int := en 0 Xs i
def hd (pref : List Nat) (i : Nat) : Int :=
  pref.foldl (fun a j => if j == i then a else c (a*(x i-x j))) 1
def H (i : Nat) : Int := hd ids i

def quotD (i : Nat) : Poly :=
  pp ((ids.filter (· != i)).map fun j => [-x j,1])

def computeW (i : Nat) : Int :=
  let f := quotD i
  c ((ids.foldl (fun r k =>
    c (r+en 0 f k * (inv (ni (k+2))-inv (ni (k+3))))) 0)
       * inv (x i*(1-x i)*H i))

def computeJ (i j : Nat) : Int :=
  let f := quotD j
  c ((ids.foldl (fun r k =>
    c (r+en 0 f k * pow (x i) (k+2) * inv (ni (k+2)))) 0)
       * inv (x j*H j))

def W : List Int := [14,36,13,36,14]
def J0 : Mat := [[35,178,88,134,79],[142,46,6,99,32],[82,48,125,128,53],
                 [139,174,138,46,29],[172,73,102,29,35]]
def atM (m : Mat) (i j : Nat) : Int := en 0 (en [] m i) j
def J1 : Mat :=
  ids.map fun i => ids.map fun j => c (atM J0 j i * en 0 W j * inv (en 0 W i))
def gam : Row := ids.map fun i => c (-(en 0 W i * H i))
def V0 : Row := ids.map fun i => inv (x i * H i)
def V1 : Row := ids.map fun i => inv ((1-x i) * H i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem fixed_data :
    pm [132] (pp (Xs.map fun z => [-z,1])) =
        pn [-1,20,-120,300,-330,132] ∧
    ids.map computeW = W ∧ ids.map (fun i => ids.map (computeJ i)) = J0 ∧
    J0.all (fun z => z.all (· != 0)) = true ∧ W.all (· != 0) = true := by decide

def plainCut (J : Mat) (fourth fifth : Nat) : Mat :=
  let r := ids.filter (· != fifth)
  [ids.map (fun i => c (atM J i fifth * inv (H i))),
   ids.map (fun i => c (x i * atM J i fifth * inv (H i))),
   ids.map (fun i => if i == fifth then 0 else c (atM J i fourth * inv (hd r i)))]

def replaceAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _::r, 0, b => b::r
  | a::r, n+1, b => a::replaceAt r n b

structure RR where
  rows : Mat
  basis : Mat

def nulls (n : Nat) (input : Mat) : RR :=
  let ix := List.range n
  let rr := List.range input.length
  let (Z,piv) : Mat × List Nat := ix.foldl (fun (Z,piv) col =>
    let k := piv.length
    match rr.find? (fun r => r >= k && atM Z r col != 0) with
    | none => (Z,piv)
    | some r =>
      let normalized := (en [] Z r).map (fun z => c (z * inv (atM Z r col)))
      let t := replaceAt (replaceAt Z r (en [] Z k)) k normalized
      let out := rr.map (fun j =>
          if j == k then normalized else
            ix.map (fun l => c (atM t j l - atM t j col * en 0 normalized l)))
      (out, cat piv [col])) (input,[])
  let B := (ix.filter (fun f => !hasN f piv)).map (fun f =>
    (List.range piv.length).foldl (fun q i =>
      replaceAt q (en 0 piv i) (c (-atM Z i f)))
      (replaceAt (List.replicate n 0) f 1))
  { rows := Z.take piv.length, basis := B }

def pairs : List (Nat × Nat) :=
  cats (ids.map (fun i => (ids.filter (· != i)).map (fun j => (i,j))))

def plainForward (A : Mat) (B : List Mat) : Bool :=
  let r := nulls 5 A
  let l := ids.map (fun i => pn [atM r.basis 0 i,atM r.basis 1 i])
  let t := ids.map (fun i => ps (en 0 gam i)
                      (pp ((ids.filter (· != i)).map (en [] l))))
  r.rows.length == 3 && r.basis.length == 2 &&
  B.all (fun Q =>
    let z := Q.map (fun q => ids.foldl (fun f i =>
      pa f (ps (en 0 q i) (en [] t i))) [])
    z.foldl gcd [] == [1] && z.any (fun f => f.length == 5))

def pairedCheck : Bool :=
  let A := pairs.map (fun (i,j) => plainCut J0 i j)
  let B := pairs.map (fun (i,j) => plainCut J1 i j)
  A.length == 20 && B.length == 20 && A.all (fun t => plainForward t B)

def insertOne (n : Nat) : List Nat → List (List Nat)
  | [] => [[n]]
  | a::as => (n::a::as)::(insertOne n as).map (a::·)

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | a::as => cats ((perms as).map (insertOne a))

def cutRow (g : Nat) (J : Mat) (regular pref : List Nat)
    (src : List (Nat × Int)) : Mat :=
  (List.range (pref.length-(g-3)-1)).map fun k =>
    regular.map fun i =>
      if hasN i pref then
        c ((src.foldl (fun acc (a,t) => c (acc+atM J i a*t)) 0)
            * inv (hd pref i) * pow (x i) k)
      else 0

def latentCuts (J : Mat) (V : Row) (eta : Nat) (O : List Nat) : Mat :=
  let reg := ids.filter (· != eta)
  cats (ids.map fun k =>
    let pref := (O.take (k+1)).filter (· != eta)
    let suf := O.drop k
    let m := pref.length
    let a5 := if m >= 4 then cats (suf.map (fun j => cutRow 5 J reg pref [(j,1)])) else []
    let tail := en 0 suf (suf.length-1)
    let a4 := if m >= 3 && suf.length >= 2 then
      cats ((suf.take (suf.length-1)).map (fun j =>
        cutRow 4 J reg pref [(j,en 0 V tail),(tail,-en 0 V j)])) else []
    let a := en 0 suf (suf.length-2)
    let b := tail
    let a3 := if m >= 2 && suf.length >= 3 then
      cats ((suf.take (suf.length-2)).map (fun j =>
        cutRow 3 J reg pref [(j,c ((x b-x a)*inv (en 0 V j))),
                              (a,c ((x j-x b)*inv (en 0 V a))),
                              (b,c ((x a-x j)*inv (en 0 V b)))])) else []
    cat a5 (cat a4 a3))

def distinctRooms (os : List (List Nat)) (J : Mat) (V : Row) (eta : Nat) : List RR :=
  os.foldl (fun acc o =>
    let r := nulls 4 (latentCuts J V eta o)
    if acc.any (fun x => x.rows == r.rows) then acc else r::acc) []

def hasRank (rs : List RR) (n : Nat) : Nat :=
  (rs.filter (fun r => r.rows.length == n)).length

def latentCheck : Bool :=
  let os := perms ids
  let z := List.range 4
  let pairCounts := ids.foldl (fun (oldCount,oldLinear,ok) eta =>
    let F := distinctRooms os J0 V0 eta
    let R := distinctRooms os J1 V1 eta
    let g := (ids.filter (· != eta)).map (en 0 gam)
    let shape := (cat F R).all (fun v =>
      (v.rows.length == 3 || v.rows.length == 4) &&
      v.rows.length + v.basis.length == 4)
    let ledger := hasRank F 3 == (if eta == 0 then 22 else 24) &&
                  hasRank R 3 == (if eta == 4 then 22 else 24) &&
                  hasRank F 4 == 1 && hasRank R 4 == 1
    let passes := F.all (fun v =>
      if v.basis.isEmpty then true else
        let q := en [] v.basis 0
        let t := z.map (fun i => c (en 0 g i *
          (z.foldl (fun a j => if i == j then a else c (a*en 0 q j)) 1)))
        R.all (fun u =>
          u.rows.any (fun row =>
            z.foldl (fun a j => c (a+en 0 row j * en 0 t j)) 0 != 0)))
    (oldCount+F.length*R.length,oldLinear+(hasRank F 3)*R.length,
     ok && shape && ledger && passes)) (0,0,true)
  os.length == 120 && pairCounts.1 == 3025 &&
  pairCounts.2.1 == 2902 && pairCounts.2.2

#guard pairedCheck
#guard latentCheck

end ERK12FiveHeadExit

