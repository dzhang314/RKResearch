module

public import Init
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineBothHeadsLive

structure Test where
  p : Nat
  f : List Nat
  w : List Nat
  cols : List (List Nat)
  defect : List Nat
  clocks : List Nat
  moments : List Nat
  nodal : List Nat
def dig (p x j : Nat) := x / p^j % p
def pack (p n : Nat) (h : Nat → Nat) := ((List.range n).map h).foldr (fun a b => a+p*b) 0
def add (z : Test) (a b : Nat) := pack z.p z.f.length (fun j => (dig z.p a j+dig z.p b j)%z.p)
def scale (z : Test) (c a : Nat) := pack z.p z.f.length (fun j => c*dig z.p a j%z.p)
def shift (z : Test) (a : Nat) :=
  let p := z.p; let n := z.f.length; let h := dig p a (n-1)
  pack p n (fun j => ((if j==0 then 0 else dig p a (j-1))+p^2-h*z.f[j]!)%p)
def mul (z : Test) (a b : Nat) :=
  let n := z.f.length
  (List.range n).foldl (fun y j => add z (shift z y) (scale z (dig z.p b (n-1-j)) a)) 0
def dot (z : Test) (a b : List Nat) := (a.zipWith (mul z) b).foldl (add z) 0
def check (z : Test) : Bool :=
  let poly := z.clocks.foldl (fun t c => (0::t).zipWith (fun a b => add z a (mul z (scale z (z.p-1) c) b)) (t++[0])) [1]
  let pair := [dot z poly z.moments, dot z poly (z.moments.drop 1)]
  z.w.length==6 && z.cols.length==4 && z.defect.length==6 && z.clocks.length==6 &&
    (z.cols.all (fun c => c.length==6 && dot z z.w c==0)) &&
    dot z z.w (z.defect.map (fun x => mul z x x)) != 0 && pair==z.nodal && pair.all (fun x => x != 0)
def allTests : List Test := [
⟨89,[33, 71],[4258, 5627, 6203, 5683, 1, 0],[[45, 7226, 1823, 6377, 1790, 6369], [10, 2565, 2279, 2184, 4527, 4981], [22, 7854, 2189, 6791, 5387, 7878], [0, 0, 2776, 6229, 1952, 2633]],[22, 392, 7054, 861, 7115, 865],[40, 6185, 4409, 4431, 6211, 70],[1, 45, 30, 67, 18, 15, 51, 78],[6363, 7212]⟩,
⟨89,[61],[6, 81, 8, 13, 1, 0],[[79, 61, 71, 39, 7, 8], [33, 73, 37, 46, 26, 20], [78, 3, 62, 65, 84, 78], [0, 0, 60, 60, 75, 54]],[5, 14, 9, 25, 41, 85],[29, 79, 40, 20, 70, 31],[1, 45, 30, 67, 18, 15, 51, 78],[46, 11]⟩,
⟨83,[1],[65, 6, 3, 43, 1, 0],[[22, 39, 41, 63, 69, 79], [15, 38, 71, 75, 7, 72], [14, 41, 50, 5, 56, 27], [0, 0, 13, 69, 65, 72]],[72, 22, 21, 10, 7, 2],[12, 47, 82, 13, 1, 72],[1, 42, 28, 21, 50, 14, 12, 52],[8, 15]⟩,
⟨83,[4],[17, 23, 18, 72, 1, 0],[[22, 75, 38, 51, 19, 36], [15, 10, 30, 36, 35, 53], [14, 39, 42, 33, 49, 69], [0, 0, 52, 0, 60, 52]],[72, 4, 64, 16, 32, 65],[12, 0, 71, 2, 37, 72],[1, 42, 28, 21, 50, 14, 12, 52],[8, 76]⟩,
⟨83,[3],[26, 21, 10, 1, 1, 0],[[20, 52, 74, 75, 63, 8], [36, 52, 48, 14, 51, 23], [15, 1, 29, 44, 2, 25], [0, 0, 69, 15, 42, 63]],[73, 57, 46, 4, 10, 79],[35, 13, 74, 10, 71, 49],[1, 42, 28, 21, 50, 14, 12, 52],[78, 39]⟩]
theorem fiveSeparatorsAndNodal : allTests.length=5 ∧ allTests.all check = true := by decide
end RKCert.Portable.SDIRK8DepthNineBothHeadsLive
#print axioms RKCert.Portable.SDIRK8DepthNineBothHeadsLive.fiveSeparatorsAndNodal
