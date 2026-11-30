module

public import Init

/-! Residues for the genuine one-direction mixed ERK10 high opening chart.
The physical rank and bridge from RK order are separate mathematical statements. -/

@[expose] public section
namespace RKCert.ERK10F13MixedOpeningScalars

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def inv (x : Int) : Int :=
  (#[0,1,7,9,10,8,11,2,5,3,4,6,12] : Array Int).getD ((x % 13).toNat) 0

def dot (a b : List Int) : Int := ((a.zipWith (· * ·) b).foldl (· + ·) 0) % 13

def det : Nat → List (List Int) → Int
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, r :: rs =>
      ((List.range r.length).foldl (fun acc j =>
        acc + (if j % 2 == 0 then 1 else -1) * r.getD j 0 *
          det n (rs.map fun s => s.eraseIdx j)) 0) % 13

def ev (x : Int) : List Int := [x, x^2, x^3, x^4]
def prim (x : Int) : List Int := [x^2*inv 2, x^3*inv 3, x^4*inv 4, x^5*inv 5]

def hullPrime (c : List Int) (x : Int) : Int :=
  ((c.filter (· != x)).foldl (fun a y => a*(x-y)) 1) % 13

def sixClocks : List Int := [1,3,4,7,10,11]
def sixMasses : List Int := [3,7,8,4,8,7]
def ordinary : List Int := [3,4,7,10,11]

def sixScaledPrim (x : Int) : List Int :=
  let w := ((sixClocks.zip sixMasses).find? fun p => p.1 == x).getD (0,0)
  (prim x).map fun a => a*w.2*hullPrime sixClocks x % 13

def difference (x z : Int) : List Int :=
  (sixScaledPrim x).zipWith (fun a b => (a-b)%13) (sixScaledPrim z)

def tripleDet (z r s : Int) : Int :=
  det 4 [ev z, ev r, difference r z, difference s z]

def tripleZeros (z : Int) : List (Int × Int) :=
  ordinary.flatMap fun r =>
    (ordinary.filter fun s => z != r && z != s && r != s && tripleDet z r s == 0).map
      fun s => (r,s)

/-- Among the five ordinary clocks of the unique six-high-label F13 mesh,
no distinct ordered triple can pass the two chronological row gates. -/
theorem six_prefix_determinants3 : tripleZeros 3 = [] := by decide +kernel
theorem six_prefix_determinants4 : tripleZeros 4 = [] := by decide +kernel
theorem six_prefix_determinants7 : tripleZeros 7 = [] := by decide +kernel
theorem six_prefix_determinants10 : tripleZeros 10 = [] := by decide +kernel
theorem six_prefix_determinants11 : tripleZeros 11 = [] := by decide +kernel

def squareProbe (c w : List Int) (k : Nat) : Int :=
  ((c.zip w).foldl (fun acc (x,m) => acc + x^k * inv (m*(hullPrime c x)^2)) 0) % 13

def zeroProbe (c w lam : List Int) : List Int :=
  (List.range 5).map (fun k => dot ((c.zip w).map fun (x,m) => m*x^k) lam) ++
    [dot (c.map fun x => (x-1)*inv (x*hullPrime c x)) lam]

def gauss : Nat → Nat → List (List Int) → Bool
  | 0, _, _ => true
  | n+1, j, rows =>
      match rows.find? (fun r => r.getD j 0 != 0) with
      | none => false
      | some r =>
        let rs := rows.erase r
        let k := inv (r.getD j 0)
        gauss n (j+1) (rs.map fun s =>
          s.zipWith (fun a b => (a-b*(s.getD j 0)*k)%13) r)

def sixMinor (c w : List Int) : Bool :=
  let a := (List.range 5).map (fun k => ((c.zip w).map fun (x,m) => m*x^k).take 6)
  let g := (c.map fun x => (x-1)*inv (x*hullPrime c x)).take 6
  gauss 6 0 (a ++ [g])

def sevenData : List (List Int × List Int × List Int) := [
 ([1,2,3,4,7,10,11],[3,0,7,8,4,8,7],[7,1,5,3,12,1,1]),
 ([1,2,3,6,8,11,12],[9,8,6,10,10,6,8],[8,11,3,10,9,11,1]),
 ([1,2,5,8,9,10,11],[8,6,3,4,11,12,3],[4,1,2,2,1,1,1]),
 ([1,3,4,5,6,9,12],[6,3,12,11,4,3,6],[9,3,7,9,10,11,1]),
 ([1,3,4,5,7,10,11],[3,7,8,0,4,8,7],[7,5,3,2,12,1,1]),
 ([1,3,4,6,7,10,11],[3,7,8,0,4,8,7],[7,5,3,8,12,1,1]),
 ([1,3,4,7,8,10,11],[3,7,8,4,0,8,7],[7,5,3,12,2,1,1]),
 ([1,3,4,7,9,10,11],[3,7,8,4,0,8,7],[7,5,3,12,1,1,1]),
 ([1,3,4,7,10,11,12],[3,7,8,4,8,7,0],[12,3,7,2,11,11,1])]

def liveSquareData : List (Int × Int) :=
  (sevenData.filter fun (_,w,_) => w.all (· != 0)).map fun (c,w,_) =>
    (squareProbe c w 0, squareProbe c w 1)

theorem seven_pure_live_square_receipts :
    liveSquareData = [(6,8),(7,0),(8,9)] := by decide +kernel

def leakGood (row : List Int × List Int × List Int) : Bool :=
  let (c,w,l) := row
  l.all (· != 0) && (zeroProbe c w l).all (· == 0) && sixMinor c w

/-- The leaking seven-site constant dual line has a representative with
every coordinate nonzero. The displayed six-by-six minor certifies rank. -/
theorem seven_leak_cofactor_units : sevenData.all leakGood = true := by decide +kernel

end RKCert.ERK10F13MixedOpeningScalars

#print axioms RKCert.ERK10F13MixedOpeningScalars.six_prefix_determinants3
#print axioms RKCert.ERK10F13MixedOpeningScalars.six_prefix_determinants4
#print axioms RKCert.ERK10F13MixedOpeningScalars.six_prefix_determinants7
#print axioms RKCert.ERK10F13MixedOpeningScalars.six_prefix_determinants10
#print axioms RKCert.ERK10F13MixedOpeningScalars.six_prefix_determinants11
#print axioms RKCert.ERK10F13MixedOpeningScalars.seven_pure_live_square_receipts
#print axioms RKCert.ERK10F13MixedOpeningScalars.seven_leak_cofactor_units
