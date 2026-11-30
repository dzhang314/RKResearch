module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M6QuietClean

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def mulLin (f : List Int) (a : Int) : List Int :=
  List.zipWith (· + ·) (f.map (-a * ·) ++ [0]) (0 :: f)

def hull (rs : List Int) : List Int :=
  rs.foldl mulLin [1]

def D : List Int :=
  [1,-27,225,-825,1485,-1287,429]

def split (p : Int) (rs : List Int) : Bool :=
  (hull rs).map (fun x => 429*x%p) == D.map (fun x => x%p)

def JxClear (f : List Int) (r : Int) : Int :=
  f.zipIdx.foldl (fun s (x,j) => s+x*(840/Int.ofNat (j+2))*r^(j+2)) 0

def contacts (rs : List Int) (diagonal : Bool) : List Int :=
  rs.flatMap fun a =>
    let q := (hull (rs.filter (· != a))).map (429 * ·)
    (rs.filter (fun r => (r == a) == diagonal)).map (JxClear q)

def checked (p : Int) (rs : List Int) (off diag : Int) : Prop :=
  split p rs = true ∧
  (contacts rs false).length = 30 ∧ (contacts rs true).length = 6 ∧
  (contacts rs false).foldl (fun z n => z*n%p) 1 = off ∧
  (contacts rs true).foldl (fun z n => z*n%p) 1 = diag

theorem p1237 : checked 1237 [184,435,507,731,803,1054] 832 1053 := by
  unfold checked
  decide

theorem p1361 : checked 1361 [228,425,610,752,937,1134] 21 669 := by
  unfold checked
  decide

theorem p202751 : checked 202751 [8122,39185,86172,116580,163567,194630] 12341 32665 := by
  unfold checked
  decide

theorem p202987 : checked 202987 [9318,19286,22445,180543,183702,193670] 117749 202187 := by
  unfold checked
  decide

end RKResearch.DIRK14.M6QuietClean

#print axioms RKResearch.DIRK14.M6QuietClean.p1237
#print axioms RKResearch.DIRK14.M6QuietClean.p1361
#print axioms RKResearch.DIRK14.M6QuietClean.p202751
#print axioms RKResearch.DIRK14.M6QuietClean.p202987
