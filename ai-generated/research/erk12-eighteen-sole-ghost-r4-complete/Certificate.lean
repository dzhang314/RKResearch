module

public import Init

/-!
Portable finite arithmetic only. The exact characteristic-zero
resultant projection is reconstructed independently by replay.py.
Here every finite continuation is checked via polynomial identities,
explicit inverse witnesses, and a quotient remainder norm.
-/

@[expose] public section
namespace ERK12SoleGhostR4

abbrev P := List Int
abbrev Q := List P

@[noinline] def ni (i : Nat) : Int := .ofNat i

def cat {α : Type} : List α → List α → List α
  | [], ys => ys
  | x::xs, ys => x::cat xs ys

def cats {α : Type} : List (List α) → List α
  | [] => []
  | z::zs => cat z (cats zs)

def entry {α : Type} (d : α) (f : List α) (i : Nat) : α :=
  f[i]?.getD d

def pn (p : Int) (a : P) : P :=
  (((a.map fun c => c % p).reverse).dropWhile (· == 0)).reverse

def pa (p : Int) (a b : P) : P :=
  pn p ((List.range (max a.length b.length)).map fun i =>
    entry 0 a i + entry 0 b i)

def scaleRaw (k : Int) : P → P
  | [] => []
  | a::xs => (a*k)::scaleRaw k xs

def ps (p k : Int) (a : P) : P := pn p (scaleRaw k a)

def sh {α : Type} (z : α) (n : Nat) (a : List α) : List α :=
  cat (List.replicate n z) a

def pm (p : Int) (a b : P) : P :=
  ((List.range a.length).foldl (fun s i =>
    pa p s (sh 0 i (ps p (entry 0 a i) b))) ([] : P))

def pw (p x : Int) (n : Nat) : Int :=
  (List.range n).foldl (fun a _ => a*x % p) 1

def ip (p x : Int) : Int := pw p x (p.toNat-2)

def premMono (p : Int) (m : P) (a : P) : P :=
  (List.range a.length).foldl (fun f _ =>
    if m.length ≤ f.length then
      pa p f (sh 0 (f.length-m.length) (ps p (-entry 0 f (f.length-1)) m))
    else f) (pn p a)

def ka (a b : P) : P := pa 13 a b
def kn (a : P) : P := ps 13 (-1) a
def km (m a b : P) : P := premMono 13 m (pm 13 a b)
def ks (k : Int) (a : P) : P := ps 13 k a
def kp (m a : P) (n : Nat) : P :=
  (List.range n).foldl (fun s _ => km m s a) [1]

def qn (q : Q) : Q := (q.reverse.dropWhile List.isEmpty).reverse

def qa (q r : Q) : Q :=
  qn ((List.range (max q.length r.length)).map fun i =>
       ka (entry [] q i) (entry [] r i))

def qneg (q : Q) : Q := q.map kn
def qs (n : Int) (a : Q) : Q := qn (a.map (ks n))
def qpk (m t : P) (a : Q) : Q := qn (a.map (km m t))

def qm (m : P) (q r : Q) : Q :=
  (List.range q.length).foldl (fun s i =>
    qa s (sh [] i (qpk m (entry [] q i) r))) []

def qe (m atX : P) (q : Q) : P :=
  q.foldr (fun t s => ka t (km m s atX)) []

def det3 {T : Type} (add mul : T → T → T) (neg : T → T)
    (a b c d e f g h i : T) : T :=
  let sub := fun u v => add u (neg v)
  add (sub (mul a (sub (mul e i) (mul f h)))
           (mul b (sub (mul d i) (mul f g))))
      (mul c (sub (mul d h) (mul e g)))

def minors {T : Type} (z : T) (add mul : T → T → T) (neg : T → T)
    (M : List T) : List T :=
  let get := entry z M
  let d := fun i j k =>
    det3 add mul neg (get i) (get (i+1)) (get (i+2))
         (get j) (get (j+1)) (get (j+2))
         (get k) (get (k+1)) (get (k+2))
  [d 0 1 2, d 0 1 3, d 0 2 3, d 1 2 3]

def integRaw : List Int := [5,9,8,1,10,1,8,9,5,2]
def integScale (i j : Nat) : Int := entry 0 integRaw (i+j)

theorem moment_table :
    (List.range 10).map (fun j =>
       (27720*(ip 13 (ni j+2)-ip 13 (ni j+3)))%13) = integRaw := by
  decide

def pQuadMoments : List P :=
  let raw : List P := [[0,0,0,-3], [0,0,15], [0,-22], [10]]
  (List.range 6).map fun j =>
    (List.range 4).foldl (fun s i => ka s (ks (integScale i j) (entry [] raw i))) []

def quadCheck (u v : P) : Bool :=
  let d := minors ([] : P) ka (pm 13) kn pQuadMoments
  let d0 := entry [] d 0
  let d1 := entry [] d 1
  d0.length == 10 && d1.length == 10 &&
    ka (pm 13 u d0) (pm 13 v d1) == [1]

structure Fibre where
  modulus : P
  leadIndex : Nat
  leadInv : P
  a : P
  bezout : List Q
  deltaInv : P
  normInv : P

def makeRaw (m : P) : List Q :=
  let x := premMono 13 m [0,1]
  let x2 := kp m x 2
  let x3 := kp m x 3
  let g : List Q := [[ks 4 x3, ks 3 x3],
                     [ks (-12) x2, ks (-12) x2],
                     [[], ks 10 x], [[10]]]
  (List.range 5).map fun i =>
    let prev := if i == 0 then [] else entry [] g (i-1)
    qa prev (qneg (qpk m x (entry [] g i)))

def moments (raw : List Q) : List Q :=
  (List.range 6).map fun j =>
    (List.range 5).foldl (fun s i => qa s
      (qs (integScale i j) (entry [] raw i))) []

def fibreCheck (f : Fibre) : Bool :=
  let m := f.modulus
  let mul := km m
  let sub := fun a b => ka a (kn b)
  let raw := makeRaw m
  let M := moments raw
  let D := minors ([] : Q) qa (qm m) qneg M
  let lc := entry [] (entry [] D f.leadIndex) 3
  let g := (List.range 4).foldl (fun s i =>
            qa s (qm m (entry [] f.bezout i) (entry [] D i))) []
  let ms := M.map (qe m f.a)
  let m0 := entry [] ms 0
  let m1 := entry [] ms 1
  let m2 := entry [] ms 2
  let m3 := entry [] ms 3
  let delta := sub (mul m1 m1) (mul m0 m2)
  let u := mul f.deltaInv (sub (mul m3 m0) (mul m2 m1))
  let v := mul f.deltaInv (sub (mul m2 m2) (mul m1 m3))
  let gate := ([] : P) :: [] ::
    (List.range 5).map (fun j => ks (entry 0 [7,9,10,8,11] j)
                         (qe m f.a (entry [] raw j)))
  let rr := gate.foldr (fun c (s : P × P) =>
             (sub c (mul v s.2), sub s.1 (mul u s.2))) ([], [])
  let norm := ka (sub (mul rr.1 rr.1) (mul u (mul rr.1 rr.2)))
                 (mul v (mul rr.2 rr.2))
  (entry 0 m (m.length-1) == 1) &&
  (mul lc f.leadInv == [1]) &&
  (g == [kn f.a, [1]]) &&
  (mul delta f.deltaInv == [1]) &&
  (mul norm f.normInv == [1])

def D5 : P := [-1,20,-120,300,-330,132]
def val (p x : Int) (a : P) : Int :=
  a.foldr (fun c t => (c+x*t)%p) 0

def split (p : Int) (roots : List Int) : Bool :=
  ((entry 0 D5 5) % p != 0) &&
  (((List.range p.toNat).map ni).filter
    (fun x => val p x D5 == 0) == roots)

def subsets : List Int → List (List Int)
  | [] => [[]]
  | a::rest =>
    let q := subsets rest
    cat q (q.map (a::·))

def invSmall (p : Int) (i : Nat) : Int :=
  let a : List Int := if p == 181 then [91,121,136,145,151]
    else [22,29,11,26,36]
  entry 0 a (i-2)

theorem primitive_denominators :
    (List.range 5).all (fun i => invSmall 181 (i+2) * ni (i+2) % 181 == 1) = true ∧
    (List.range 5).all (fun i => invSmall 43 (i+2) * ni (i+2) % 43 == 1) = true := by
  decide

def poleTest (p x : Int) (a : P) : Int :=
  (List.range a.length).foldl (fun z i =>
    (z + entry 0 a i *
        (pw p x (i+2) * invSmall p (i+2) -
         pw p x (i+3) * invSmall p (i+3))) % p) 0

def poleTests (p : Int) (d : Nat) (roots : P) : List Int :=
  cats (((subsets (0::roots)).filter (fun rs => rs.length == d)).map
    (fun rs =>
      let a := rs.foldl (fun f x => pm p f [-x,1]) [1]
      (roots.filter (fun x => !rs.contains x)).map (fun x => poleTest p x a)))

def poleBucket (p : Int) (d : Nat) (roots : P) (n : Nat) (product : Int) : Bool :=
  let vals := poleTests p d roots
  vals.length == n && vals.foldl (fun r s => r*s%p) 1 == product

#guard split 181 [52,81,91,101,130]
#guard split 43 [2,9,22,35,42]
#guard poleBucket 181 0 [52,81,91,101,130] 5 71
#guard poleBucket 181 1 [52,81,91,101,130] 25 32
#guard poleBucket 181 2 [52,81,91,101,130] 50 167
#guard poleBucket 43 3 [2,9,22,35,42] 50 11

def phi : P := [382812500000,-22739062500000,657779062500000,-12338371500000000,168585961818750000,-1786998387720000000,15282254932738500000,-108270421793285062500,647565481824523312500,-3315582137506412756250,14686474354122358518750,-56738434024697218537500,192383162773063948091250,-575308666787896442109375,1523009294698508359081875,-3579241359965979507359625,7482395488298858559990000,-13932293187240456870390750,23122299643997571431938350,-34205662203010685232570450,45081439845401326219003800,-52873869808902957258333780,55088283459741754075753680,-50860004082840651956766300,41473221821019155044549188,-29743993993930483986202176,18661291147566189353423808,-10172980788243744993984000,4777239633102697103237664,-1911289235153089000987008,642133146520238352908544,-177690869648706575589120,39422248542098503006464,-6739696294516592225280,833368571967415486464,-66324549998787784704,2550944230722607104]
def quadU : P := [4,2,8,10,3,4,8,10,9]
def quadV : P := [2,1,10,3,5,9,7,7,7]
def fibre0 : Fibre := {
  modulus := [12,9,1]
  leadIndex := 0
  leadInv := [2,9]
  a := [9,3]
  bezout := [[[10,10],[11,5]],[[9,3],[2,12]],[],[]]
  deltaInv := [7,1]
  normInv := [8,3]
}
def fibre1 : Fibre := {
  modulus := [8,4,6,4,1]
  leadIndex := 0
  leadInv := [11,11,12,5]
  a := [6,3,8,6]
  bezout := [[[10,7,5,7],[3,9,1,12]],[[1,0,11,5],[12,7,12,4]],[],[]]
  deltaInv := [1,6,3,6]
  normInv := [11,2,7,6]
}
def fibre2 : Fibre := {
  modulus := [2,4,6,3,10,8,8,0,1]
  leadIndex := 0
  leadInv := [1,8,4,12,3,2,0,2]
  a := [11,0,10,9,8,0,3,10]
  bezout := [[[3,11,2,3,8,5,8,7],[8,3,12,4,8,9,10,12]],[[11,8,0,5,6,6,6,12],[8,6,6,7,10,9,5,3]],[],[]]
  deltaInv := [0,12,11,0,9,6,9,3]
  normInv := [5,5,6,0,12,5,11,10]
}
def fibre3 : Fibre := {
  modulus := [4,12,3,9,12,9,12,6,2,8,1,12,9,4,9,4,12,12,2,7,12,0,1]
  leadIndex := 0
  leadInv := [8,8,6,10,11,2,9,8,12,8,12,3,11,2,7,8,2,5,8,5,8,3]
  a := [5,9,4,10,7,12,12,8,0,7,1,6,6,1,0,9,12,2,8,10,1,3]
  bezout := [[[0,4,9,4,12,7,6,10,3,1,10,1,0,3,7,11,6,4,0,6,3,6],[11,11,12,1,9,2,10,10,4,11,10,4,9,7,9,12,4,12,9,4,9,1]],[[5,0,2,11,2,10,12,8,2,8,6,12,1,9,4,11,5,9,11,6,11,7],[4,0,2,0,6,9,6,10,10,9,9,10,12,8,9,12,4,2,0,12,2,12]],[],[]]
  deltaInv := [6,7,1,1,9,12,0,5,7,10,0,3,3,2,1,10,3,9,10,0,7,7]
  normInv := [7,10,5,5,1,9,10,4,7,1,2,4,7,11,5,3,2,5,0,9,5,2]
}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem quadratics : quadCheck quadU quadV = true := by decide

def factorCheck : Bool :=
  let fl := [fibre0.modulus,fibre1.modulus,fibre2.modulus,fibre3.modulus]
  let lc := entry 0 phi 36 % 13
  phi.length == 37 && lc != 0 &&
  fl.map List.length == [3,5,9,23] &&
  (fl.foldl (pm 13) [1]) == ps 13 (ip 13 lc) phi
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phi_split : factorCheck = true := by decide

#guard fibreCheck fibre0
#guard fibreCheck fibre1
#guard fibreCheck fibre2
#guard fibreCheck fibre3

end ERK12SoleGhostR4
