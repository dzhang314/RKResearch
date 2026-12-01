module
public import Init

@[expose] public section

namespace ERK12.FiveHeadFourAdjointTrace

def xi : List Int := [64,163,240,317,416]
def fixed : List Int := 0 :: xi

def jf42 (y : Int) : Int :=
  y*y*(792*y^5-2310*y^4+2520*y^3-1260*y*y+280*y-21)

def g60 (a b c x y : Int) : Int :=
  let u := -a*b*c
  let v := a*b+a*c+b*c
  let w := -(a+b+c)
  (-30)*x*u*y*y+20*(u-x*v)*y^3+15*(v-x*w)*y^4+12*(w-x)*y^5+10*y^6

def det (a b c x y : Int) : Int :=
  (jf42 x * g60 a b c x y - jf42 y * g60 a b c x x) % 479

def gates : List Int :=
  fixed.flatMap (fun a => fixed.flatMap (fun b => fixed.flatMap (fun c =>
    if a<b ∧ b<c then
      let xs := xi.filter (fun x => x≠a ∧ x≠b ∧ x≠c)
      xs.flatMap (fun x => (xs.filter (fun y=>y≠x)).map (det a b c x))
    else [])))

set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

theorem primeCheck : (List.range 20).all (fun n => 479%(n+2) != 0) = true :=
  by decide

theorem fixedRoots : xi.all (fun x =>
  (132*x^5-330*x^4+300*x^3-120*x^2+20*x-1)%479 == 0) = true :=
  by decide

theorem allGates : gates.length = 80 ∧ gates.all (· != 0) = true ∧
    gates.foldl (fun a b => (a*b)%479) 1 = 363 := by decide

end ERK12.FiveHeadFourAdjointTrace
