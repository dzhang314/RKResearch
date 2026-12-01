module
public import Init

@[expose] public section

namespace ERK12.EarlySolitaryRepeat

abbrev Term := Int × Nat × Nat
abbrev Poly := List Term

def times (p q : Poly) : Poly :=
  p.flatMap (fun (a,i,j) => q.map (fun (b,k,l) => (a*b,i+k,j+l)))

def neg (p : Poly) : Poly := p.map (fun (a,i,j) => (-a,i,j))

def coeff (p : Poly) (i j : Nat) : Int :=
  p.foldl (fun s (a,k,l) => if i == k && j == l then s+a else s) 0

def L1 : Poly := [(3,1,0), (-2,0,2), (1,0,1)]
def N1 : Poly := [(3,0,1), (-2,1,1), (1,1,0)]
def L2 : Poly := [(-4,0,2), (5,0,1), (3,1,1), (-3,1,0)]
def N2 : Poly := [(3,2,0), (-4,1,1), (-4,1,0), (6,0,1)]

def left : Poly := times N1 L2 ++ neg (times N2 L1)
def rootDiff : Poly := [(1,1,0), (-1,0,1)]
def right : Poly := times [(-9,1,0), (9,0,0)] (times rootDiff rootDiff)

theorem supportCheck :
    (left ++ right).all (fun (_,i,j) => i < 4 && j < 4) = true := by
  decide

theorem exactCoefficients :
    (List.range 4).all (fun i => (List.range 4).all
      (fun j => coeff left i j == coeff right i j)) = true := by
  decide

theorem clearedTapIdentity (t : Int) :
    4 * (4 - 2*t) - 8 * (t+4) = -16 * (t+1) := by
  omega

end ERK12.EarlySolitaryRepeat
