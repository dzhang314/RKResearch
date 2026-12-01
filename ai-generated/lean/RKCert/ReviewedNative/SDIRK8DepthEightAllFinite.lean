module

public import Init
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthEightAllFinite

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
def neg (n a : Nat) := pack n (fun j => (prime-dig a j)%prime)
def lin (f : List Nat) (a : List Nat) (t : Nat) : List Nat :=
  (0::a).zipWith (fun x y => add f.length x (mul f (neg f.length t) y)) (a++[0])
structure Nod where
  f : List Nat
  roots : List Nat
  moms : List Nat
  expect : Nat
def nodok (r : Nod) : Bool :=
  let poly := r.roots.foldl (lin r.f) [1]
  let s := (poly.zipWith (mul r.f) r.moms).foldl (add r.f.length) 0
  r.roots.length+1==r.moms.length && s==r.expect && s != 0
def nodal : List Nod := [
⟨[219],[867, 290, 449, 883, 303, 655, 1007],[1, 505, 673, 757, 202, 841, 865, 883],872⟩,
⟨[884, 208],[342863, 4748, 4748, 153057, 1013034, 1016061, 1007],[1, 505, 673, 757, 202, 841, 865, 883],30061⟩,
⟨[884, 208],[314, 707, 342863, 4748, 153057],[251903, 1007425, 399514, 668962, 977287, 932832],486463⟩]
def clocks : List Nat := [314, 707, 867, 290, 449, 883, 303, 655, 1007]
def weights : List Nat := [861, 157, 665, 584, 135, 857, 14, 695, 69]
def taps : List Nat := [386, 547, 1005, 895, 558, 265, 639, 203, 547]
def invWeights : List Nat := [934, 527, 965, 330, 867, 697, 937, 241, 117]
def moments (q : List Nat) (j : Nat) := (clocks.zipWith (fun c b => b*c^j) q).sum % prime
def sqRows := taps.zipWith (fun t i => (t*t*i)%prime) invWeights
def physical : Bool :=
  clocks.length==9 && weights.length==9 && taps.length==9 && invWeights.length==9 &&
  (weights.zipWith (fun b i => (b*i)%prime==1) invWeights).all id &&
  (List.range 8).all (fun j => ((j+1)*moments weights j)%prime==1) &&
  (List.range 5).all (fun j => moments taps j==0) &&
  moments sqRows 0==379 && moments sqRows 1==665 && moments sqRows 0 != 0 && moments sqRows 1 != 0
theorem nodalControls : nodal.all nodok = true := by decide
theorem individualSourceSquares : physical = true := by decide
end RKCert.Portable.SDIRK8DepthEightAllFinite
#print axioms RKCert.Portable.SDIRK8DepthEightAllFinite.nodalControls
#print axioms RKCert.Portable.SDIRK8DepthEightAllFinite.individualSourceSquares
