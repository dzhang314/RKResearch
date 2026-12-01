module

public import Init
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthEightLongFrontFinite

def prime : Nat := 1009
def dig (x j : Nat) := x / prime^j % prime
def pack (n : Nat) (f : Nat → Nat) := ((List.range n).map f).foldr (fun a b => a+prime*b) 0
def add (n a b : Nat) := pack n (fun j => (dig a j+dig b j)%prime)
def scale (n c a : Nat) := pack n (fun j => c*dig a j%prime)
def shift (f : List Nat) (a : Nat) :=
  let n := f.length
  let h := dig a (n-1)
  pack n (fun j => ((if j==0 then 0 else dig a (j-1))+prime^2-h*f[j]!)%prime)
def mul (f : List Nat) (a b : Nat) :=
  let n := f.length
  (List.range n).foldl (fun y j => add n (shift f y) (scale n (dig b (n-1-j)) a)) 0
structure Receipt where
  f : List Nat
  square : Bool
  a : List Nat
  b : List Nat
  expected : Nat
def ok (r : Receipt) : Bool :=
  let b := if r.square then r.b.map (fun x => mul r.f x x) else r.b
  let d := (r.a.zipWith (mul r.f) b).foldl (add r.f.length) 0
  r.a.length==5 && b.length==5 && d==r.expected && d != 0
def components : List Receipt := [
⟨[453, 245, 758],false,[708169744, 309581121, 878219132, 865164534, 1],[136689, 677773, 956119, 1001281, 746745],81084031⟩,
⟨[1005, 636, 553],false,[1022579528, 460045583, 342579681, 444016187, 1],[107413, 981896, 693652, 999425, 572001],291235514⟩,
⟨[721],true,[817, 173, 200, 325, 538],[509, 153, 688, 758, 771],505⟩,
⟨[884, 208],true,[568705, 426125, 939417, 137258, 578116],[509, 953956, 361270, 688759, 590108],219979⟩]
def rankCases : List (List Nat) := [[337, 119, 872, 282, 656], [442, 195, 456, 685, 1000], [795, 143, 653, 605, 472]]
def rankTest : List Nat → Bool
  | [a,b,c,d,e] => b != 0 && e != 0 && (c*b*b + e*a*a + prime^3 - d*a*b)%prime != 0
  | _ => false
theorem allFourComponentChecks : components.length=4 ∧ components.all ok = true := by decide
theorem singularComponentChecks : rankCases.length=3 ∧ rankCases.all rankTest = true := by decide
end RKCert.Portable.SDIRK8DepthEightLongFrontFinite
#print axioms RKCert.Portable.SDIRK8DepthEightLongFrontFinite.allFourComponentChecks
#print axioms RKCert.Portable.SDIRK8DepthEightLongFrontFinite.singularComponentChecks
