module

public import Init

@[expose] public section

namespace DIRK11F331Portable

def a : Array (Array Nat) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[89, 89, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[37, 179, 319, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[311, 110, 16, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[314, 0, 236, 290, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[293, 325, 0, 150, 315, 102, 0, 0, 0, 0, 0, 0, 0], #[16, 285, 206, 235, 154, 227, 0, 0, 0, 0, 0, 0, 0], #[131, 224, 173, 330, 289, 213, 134, 57, 0, 0, 0, 0, 0], #[256, 0, 271, 212, 6, 202, 300, 200, 0, 0, 0, 0, 0], #[186, 0, 21, 325, 110, 39, 17, 4, 173, 293, 0, 0, 0], #[296, 0, 35, 312, 107, 230, 58, 326, 193, 62, 174, 0, 0], #[114, 0, 157, 36, 33, 221, 109, 194, 64, 228, 250, 304, 0], #[256, 0, 314, 271, 92, 161, 253, 21, 76, 233, 196, 114, 0]]
def b : Array Nat := #[264, 0, 0, 0, 297, 0, 0, 0, 71, 227, 74, 137, 255]
def c : Array Nat := #[0, 178, 204, 142, 178, 192, 130, 227, 123, 175, 138, 55, 1]

def scalar (n : Nat) : Nat :=
  (List.range 13).foldl (fun z i => (z + b.getD i 0 * (c.getD i 0)^n) % 331) 0

theorem nodes :
    (List.range 13).all (fun i =>
      (((a.getD i #[]).foldl (·+·) 0) % 331) == c.getD i 0) = true := by decide

theorem scalar_through_11 :
    (List.range 11).all (fun n => ((n+1)*scalar n)%331 == 1) = true := by decide

theorem bush12 : (12 * scalar 11 + 330) % 331 = 125 := by decide

theorem def_inv : (125 * 143) % 331 = 1 := by decide

end DIRK11F331Portable

#print axioms DIRK11F331Portable.nodes
#print axioms DIRK11F331Portable.scalar_through_11
#print axioms DIRK11F331Portable.bush12
#print axioms DIRK11F331Portable.def_inv
