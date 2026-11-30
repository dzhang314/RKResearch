module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.ZeroCoreTwoEnds

abbrev Poly := List Int

def add : Poly → Poly → Poly
  | [], g => g
  | f, [] => f
  | x :: f, y :: g => (x+y) :: add f g
def scale (k : Int) (f : Poly) : Poly := f.map (k*·)
def sub (f g : Poly) : Poly := add f (scale (-1) g)
def mul : Poly → Poly → Poly
  | [], _ => []
  | x :: f, g => add (scale x g) (0 :: mul f g)
def norm (f : Poly) : Poly := (f.reverse.dropWhile (· == 0)).reverse

def det3 (f g h : Poly × Poly × Poly) : Poly :=
  let (a,b,c) := f
  let (d,e,r) := g
  let (k,l,m) := h
  norm (add (sub (mul a (sub (mul e m) (mul r l)))
                 (mul b (sub (mul d m) (mul r k))))
            (mul c (sub (mul d l) (mul e k))))

def quartic : Poly := [36,-200,435,-420,150]
def det : Poly :=
  det3 ([0,0,6],[0,0,0,4],[0,0,0,0,3])
       ([20,-30],[15,-20],[12,-15])
       ([15,-20],[12,-15],[10,-12])

theorem determinant : det = [0,0] ++ quartic := by decide

def squareDecomposition : Poly :=
  let z : Poly := [-7,10]
  let u := sub (mul z z) [5]
  let v := sub (scale 9 z) [13]
  add (add (scale 27 (mul u u)) (scale 2 (mul v v))) [976]

theorem positiveCoefficients : scale 1800 quartic = squareDecomposition := by decide

theorem grades :
    4+2=6 ∧ 2+3+1=6 ∧ 2+2+1+1=6 ∧ 2+5=7 := by decide

end RKCert.Research.ERK12.ZeroCoreTwoEnds
