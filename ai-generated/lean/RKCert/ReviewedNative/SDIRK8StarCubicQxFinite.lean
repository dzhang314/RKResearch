module

public import Init

/-! Kernel-computed linear rank, monic recovery, and quadratic Bézout
certificates for the two reduced terminal contacts at p = 977.
The explicit vectors are rebuilt by qx.py. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8StarCubicQxFinite

structure Mode where
  gamma : Int
  sys : List (List Int)
  sol : List Int
  w : List Int
  sixth : List Int
  bezW : List Int
  bezSixth : List Int

-- BEGIN LEAN QX VECTORS
def modes : List Mode := [

  ⟨821, [[269, 17, 952, 518], [224, 123, 578, 333], [523, 195, 119, 85]], [412, 9, 745], [9, 412, 1], [85, 242, 47], [696, 634], [547, 818]⟩,
  ⟨919, [[905, 273, 217, 387], [839, 638, 421, 205], [891, 727, 642, 610]], [797, 484, 4], [484, 797, 1], [489, 14, 311], [538, 693], [936, 780]⟩,
]
-- END LEAN QX VECTORS

def c (a : List Int) (i : Nat) : Int := a[i]?.getD 0

def det3 (R : List (List Int)) : Int :=
  let a := R[0]?.getD []
  let b := R[1]?.getD []
  let d := R[2]?.getD []
  c a 0 * (c b 1 * c d 2 - c b 2 * c d 1) -
    c a 1 * (c b 0 * c d 2 - c b 2 * c d 0) +
    c a 2 * (c b 0 * c d 1 - c b 1 * c d 0)

def prodCoeff (a b : List Int) (j : Nat) : Int :=
  (List.range (j+1)).foldl (fun s i => s + c a i * c b (j-i)) 0

def verify (m : Mode) : Bool :=
  m.sys.length == 3 && m.sys.all (fun row => row.length == 4) &&
  m.sol.length == 3 && det3 m.sys % 977 != 0 &&
  m.sys.all (fun row => ((List.range 3).foldl
    (fun s i => s + c row i * c m.sol i) 0 - c row 3) % 977 == 0) &&
  m.w == [c m.sol 1, c m.sol 0, 1] &&
  m.sixth.length == 3 && c m.sixth 2 % 977 != 0 &&
  decide (m.bezW.length ≤ 2) && decide (m.bezSixth.length ≤ 2) &&
  (List.range 4).all (fun i =>
    (prodCoeff m.w m.bezW i + prodCoeff m.sixth m.bezSixth i) % 977 ==
      if i == 0 then 1 else 0)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 400000 in
theorem bothMonicAndSixthContactsFinite :
    modes.map (·.gamma) = [821,919] ∧ modes.all verify = true := by
  decide

#print axioms bothMonicAndSixthContactsFinite
end RKCert.Portable.SDIRK8StarCubicQxFinite
