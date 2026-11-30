module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.CyclicTwoHeadFit

def p : Int := 2267
def roots : List Int := [412,790,1234,1300,1419]

def jacobi (x : Int) : Int :=
  (462*x^5-1260*x^4+1260*x^3-560*x^2+105*x-6)%p

def mulLinear (x : Int) (cs : List Int) : List Int :=
  List.zipWith (· + ·) ((cs.map fun c => -x*c) ++ [0]) (0::cs)

def hull (xs : List Int) : List Int := xs.foldl (fun cs x => mulLinear x cs) [1]

def primitive60 (q : List Int) (x : Int) : Int :=
  let ns := [30,20,15,12]
  (((q.zip ns).zipIdx).map fun ((c,n),i) => c*n*x^(i+2)).sum % p

def witnesses : List Int :=
  roots.flatMap fun x =>
    (roots.filter (· != x)).map fun y =>
      primitive60 (hull (roots.filter fun a => a != x && a != y)) x

theorem rooted : roots.all (fun x => x != 0 && jacobi x == 0) = true := by decide

theorem allOmittedRoots :
    witnesses.length = 20 ∧ (witnesses.foldl (· * ·) 1)%p = 25 := by decide

theorem budgets :
    1+4+6 = 11 ∧ 1+4+1+6 = 12 ∧ 1+8+2 = 11 ∧
    5+(5+1) = 11 ∧ 5+(6+1) = 12 ∧ 13-3-1 ≥ 6+2 := by decide

theorem activeRoom :
    19-3-2 = 14 ∧ 14-6 = 8 ∧ 14-3 = 11 ∧ 14-2 = 12 ∧ 14-1 = 13 := by decide

end RKCert.Research.ERK12.CyclicTwoHeadFit
