module

/-!
Core computation of the actual mod-17 aggregate quadrature, zero head
score, and short top-cut table of the non-AP remainder. The analytic
weighted-chronology connection is proved separately.
-/@[expose] public section
namespace RKResearch.Certified.DIRK12NonAPHeadDebitSeventeen
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def invTable : List Int := [0,1,9,6,13,7,3,5,15,2,12,14,10,4,11,8,16]
def div (a b : Int) : Int := (a * invTable[(b % 17).toNat]!) % 17
def lin (p : List Int) (a b : Int) : List Int :=
  List.zipWith (fun u v => (u+v)%17) ((p.map (a*·))++[0]) (0::p.map (b*·))
def nodal (xs : List Int) : List Int := xs.foldl (fun p x => lin p (-x) 1) [1]
def integ (p : List Int) : Int :=
  ((p.zip (List.range p.length)).foldl (fun s t => s + div t.1 (Int.ofNat t.2+1)) 0) % 17
def evalPoly (p : List Int) (x : Int) : Int :=
  p.reverse.foldl (fun s z => (s*x+z)%17) 0
def wgt (sites : List Int) (x : Int) : Int :=
  let r := sites.filter (· != x)
  div (integ (nodal r)) (r.foldl (fun z y => (z*(x-y))%17) 1)
def remSites : List Int := [1,3,13,6,9,12,15]
def deltas : List Int := [2,13,6,16,0,11,4]
def delta (x : Int) : Int :=
  ((remSites.zip deltas).filter (fun t => t.1 == x)).foldl (fun s t => s+t.2) 0
def cases : List (List Int × Int) :=
  [([8,11,4,2],4), ([8,14,10,5],14), ([8,14,7,4],14), ([8,14,5,4],8),
   ([11,4,8,2],4), ([14,4,7,8],14), ([4,7,8,10],10)]
def pairs : List (Int × Int) := [(1,3),(1,13),(1,15),(3,13),(3,15),(13,15)]
def targets : List (List Int) :=
  [[1,0,4,12,14,5],[0,3,2,6,4,15],[2,14,6,1,7,12],[2,1,3,9,1,15],
   [1,0,4,12,14,5],[2,14,6,1,7,12],[2,14,6,1,7,12]]

def headWeight (i : Nat) : Int :=
  let h := cases[i]!
  wgt (0::remSites++h.1) h.2
def reflectPow (p : List Int) (j : Nat) : List Int :=
  Nat.rec p (fun _ q => lin q 1 (-1)) j
def slack (i j : Nat) : Int :=
  let h := cases[i]!
  let (g,k) := pairs[j]!
  let site := 0::remSites++h.1
  let q := nodal (0::(h.1.filter (· != h.2)).map (fun u => 1-u))
  let l := -div (wgt site g*evalPoly q (1-g)) (delta g)
  let r := -div (wgt site k*evalPoly q (1-k)) (delta k)
  let b := div (r-l) (k-g)
  let a := l-b*g
  let f := nodal (0::remSites.filter (fun u => u != g && u != k))
  let I := fun z => integ (reflectPow f z)
  let P := (q.zip (List.range q.length)).foldl
    (fun s t => s+div (t.1*I (t.2+1)) (Int.ofNat t.2+1)) 0
  let W4 := div (I 4) 24
  let W5 := div (I 5) 30
  (P-a*W4-b*(W4-W5))%17

theorem zero_head : ∀ i : Fin 7, headWeight i.val = 0 := by decide
theorem exact_debits : ∀ (i : Fin 7) (j : Fin 6),
    slack i.val j.val = (targets[i.val]!)[j.val]! := by decide

end RKResearch.Certified.DIRK12NonAPHeadDebitSeventeen
#print axioms RKResearch.Certified.DIRK12NonAPHeadDebitSeventeen.zero_head
#print axioms RKResearch.Certified.DIRK12NonAPHeadDebitSeventeen.exact_debits
