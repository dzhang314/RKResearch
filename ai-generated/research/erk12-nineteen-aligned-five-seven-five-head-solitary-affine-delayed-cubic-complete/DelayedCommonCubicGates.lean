module
public import Init

@[expose] public section

namespace ERK12.AffineDelayedCubic

def sites : List Int := [64,163,240,317,416]
def red (x : Int) : Int := x%479
def inv (x : Int) : Int :=
  -- 477 = 479−2; every use also checks the inverse by multiplication.
  ([1,1,1,0,1,1,1,0,1] : List Nat).foldl
    (fun a b => if b == 0 then red (a*a) else red (a*a*x)) 1
def unit (x : Int) : Bool := red (x*inv x) == 1

def gate (xi th : Int) : Bool :=
  match sites.filter (fun a => a != xi && a != th) with
  | [a,b,c] =>
    let p0 := red (-a*b*c)
    let p1 := red (a*b+a*c+b*c)
    let p2 := red (-a-b-c)
    let P := fun x : Int => red (p0+p1*x+p2*x*x+x^3)
    let J1 := red (30*p0*xi^2+20*p1*xi^3+15*p2*xi^4+12*xi^5)
    let J2 := red (20*p0*xi^3+15*p1*xi^4+12*p2*xi^5+10*xi^6)
    let p := red (J2*inv J1)
    let t := red (p*inv 2)
    let u := red (t^3)
    let pt := P t
    let pp := P p
    let s0 := red (1+pt*inv u)
    let aa := red (s0*(p-th)*u*inv (3*pp))
    let bb := red (s0*t*t*(t*pp-(p-th)*(pp+t*(p1+2*p2*p+3*p^2)))*inv (3*pp^2))
    let l0 := red (aa-p*bb)
    let ec4 := red (12*bb-3*s0)
    let ec3 := red (12*(l0+p2*bb)+s0*(15*t+3*th))
    let ec2 := red (12*(p2*l0+p1*bb)-s0*(20*t^2+15*th*t))
    let ec1 := red (12*(p1*l0+p0*bb)+20*s0*th*t^2)
    let ec0 := red (12*p0*l0)
    let e2 := ec4
    let e1 := red (ec3+2*p*e2)
    let e0 := red (ec2+2*p*e1-p^2*e2)
    let g9 := red (e0+xi*e1+xi^2*e2)
    let g10 := red (t*(6*aa+8*t*bb)*(5*t*e2+e1)+(aa+t*bb)*(3*e0-20*t^2*e2))
    unit J1 && unit 2 && unit u && unit (3*pp) && unit (3*pp^2) &&
      (ec1 == red (-2*p*e0+p^2*e1)) && (ec0 == red (p^2*e0)) &&
      g9 != 0 && g10 != 0
  | _ => false

set_option maxRecDepth 5000
set_option maxHeartbeats 400000

theorem primeCheck : (List.range 21).all (fun n => 479%(n+2) != 0) = true :=
  by decide

theorem nodeCheck :
    sites.all (fun x => red (132*x^5-330*x^4+300*x^3-120*x^2+20*x-1)==0) =
      true := by decide

theorem xi64 : (sites.filter (· != 64)).all (gate 64) = true := by decide
theorem xi163 : (sites.filter (· != 163)).all (gate 163) = true := by decide
theorem xi240 : (sites.filter (· != 240)).all (gate 240) = true := by decide
theorem xi317 : (sites.filter (· != 317)).all (gate 317) = true := by decide
theorem xi416 : (sites.filter (· != 416)).all (gate 416) = true := by decide

end ERK12.AffineDelayedCubic
