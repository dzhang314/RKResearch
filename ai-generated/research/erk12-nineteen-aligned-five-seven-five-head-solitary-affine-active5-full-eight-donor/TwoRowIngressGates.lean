module
public import Init

@[expose] public section

namespace ERK12.CompensatedTwoRowIngress

abbrev Powers := Nat × Nat × Nat
abbrev Poly := List (Powers × Int)

def con (a : Int) : Poly := [((0,0,0),a)]
def xx : Poly := [((1,0,0),1)]
def yy : Poly := [((0,1,0),1)]
def gg : Poly := [((0,0,1),1)]
def scale (g : Int) (p : Poly) : Poly := p.map fun (e,a) => (e,g*a)
def sum (x : List Poly) : Poly := x.flatten
def mul (p q : Poly) : Poly := p.flatMap fun ((i,j,k),a) =>
  q.map fun ((l,m,n),b) => ((i+l,j+m,k+n),a*b)
def pow (p : Poly) : Nat → Poly
  | 0 => con 1
  | n+1 => mul p (pow p n)
def evalCoeff (p : Poly) (e : Powers) : Int := p.foldl
  (fun a (f,c) => if f == e then a+c else a) 0
def same (p q : Poly) : Bool :=
  (p++q).all fun (e,_) => evalCoeff p e == evalCoeff q e

def ym2 : Poly := sum [yy,con (-2)]
def xp3 : Poly := sum [xx,con 3]
def k4 : Poly := mul ym2 (sum [mul (pow yy 2) ym2,gg])
def m12 : Poly := sum [
  scale (-12) (pow yy 2), scale 4 (pow yy 3),
  mul (sum [con 32,scale (-24) yy]) gg,
  scale 3 (mul (sum [con 1,scale (-1) xx]) k4)]
def e60 : Poly := sum [
  scale 12 (pow yy 5),scale (-15) (mul xp3 (pow yy 4)),
  scale 20 (mul (sum [con 2,scale 3 xx]) (pow yy 3)),
  scale (-60) (mul xx (pow yy 2)),
  mul gg (sum [
    scale 12 (sum [pow yy 2,con (-2)]),
    scale (-15) (mul xp3 ym2),
    scale (-20) (sum [con 2,scale 3 xx]),scale 60 xx]),
  scale (-1) m12]

set_option maxRecDepth 4000

-- In dimensionless variables this is 60 times the actual compensated fourth
-- primitive tested against the true chronological (1,2,x) donor hull.
theorem rowSevenFactor :
    same e60 (scale (-12) (mul (sum [xx,scale (-1) yy]) k4)) = true :=
  by decide

-- This is 20 multiplied by q4(x)/t^5, after the literal row-six test
-- G(x)=x²(2−x) is substituted and its nonzero factors are canceled.
theorem rowSixQuartic :
    same (sum [scale 8 (sum [con 3,scale (-1) xx]),
      scale 4 (mul (sum [xx,con (-2)]) (sum [xx,con 4]))])
      (scale 4 (sum [pow xx 2,con (-2)])) = true :=
  by decide

end ERK12.CompensatedTwoRowIngress
