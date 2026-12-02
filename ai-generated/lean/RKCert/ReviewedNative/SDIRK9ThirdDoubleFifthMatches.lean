module

public import Init

set_option maxRecDepth 32768

/-! Every nonconstant residue-field veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdDoubleFifthMatches
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [31, 1]
def g0 : List Nat := [1]
def a0 : List Nat := []
def b0 : List Nat := [1]
theorem unit0_0 : window 271 0 1 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [2, 1]
def g1 : List Nat := [1]
def a1 : List Nat := []
def b1 : List Nat := [1]
theorem unit1_0 : window 271 0 1 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [241, 232, 1]
def g2 : List Nat := [190, 1]
def a2 : List Nat := [201]
def b2 : List Nat := [230, 70]
theorem unit2_0 : window 271 0 3 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [215, 1]
def g3 : List Nat := [1]
def a3 : List Nat := []
def b3 : List Nat := [1]
theorem unit3_0 : window 271 0 1 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [239, 1]
def g4 : List Nat := [1]
def a4 : List Nat := []
def b4 : List Nat := [1]
theorem unit4_0 : window 271 0 1 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [64, 40, 1]
def g5 : List Nat := [41, 1]
def a5 : List Nat := [191]
def b5 : List Nat := [191, 80]
theorem unit5_0 : window 271 0 3 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [188, 248, 1]
def g6 : List Nat := [175, 1]
def a6 : List Nat := [215]
def b6 : List Nat := [23, 56]
theorem unit6_0 : window 271 0 3 f6 g6 a6 b6 = true := by decide
def f7 : List Nat := [10, 1]
def g7 : List Nat := [1]
def a7 : List Nat := []
def b7 : List Nat := [1]
theorem unit7_0 : window 271 0 1 f7 g7 a7 b7 = true := by decide
def f8 : List Nat := [84, 1]
def g8 : List Nat := [1]
def a8 : List Nat := []
def b8 : List Nat := [1]
theorem unit8_0 : window 271 0 1 f8 g8 a8 b8 = true := by decide
def f9 : List Nat := [85, 1]
def g9 : List Nat := [1]
def a9 : List Nat := []
def b9 : List Nat := [1]
theorem unit9_0 : window 271 0 1 f9 g9 a9 b9 = true := by decide
def f10 : List Nat := [222, 248, 1]
def g10 : List Nat := [166, 1]
def a10 : List Nat := [83]
def b10 : List Nat := [240, 188]
theorem unit10_0 : window 271 0 3 f10 g10 a10 b10 = true := by decide
def f11 : List Nat := [15, 1]
def g11 : List Nat := [1]
def a11 : List Nat := []
def b11 : List Nat := [1]
theorem unit11_0 : window 271 0 1 f11 g11 a11 b11 = true := by decide
def f12 : List Nat := [146, 1]
def g12 : List Nat := [1]
def a12 : List Nat := []
def b12 : List Nat := [1]
theorem unit12_0 : window 271 0 1 f12 g12 a12 b12 = true := by decide
def f13 : List Nat := [138, 56, 1]
def g13 : List Nat := [250, 1]
def a13 : List Nat := [250]
def b13 : List Nat := [262, 21]
theorem unit13_0 : window 271 0 3 f13 g13 a13 b13 = true := by decide
def f14 : List Nat := [59, 1]
def g14 : List Nat := [1]
def a14 : List Nat := []
def b14 : List Nat := [1]
theorem unit14_0 : window 271 0 1 f14 g14 a14 b14 = true := by decide
def f15 : List Nat := [154, 143, 77, 194, 1]
def g15 : List Nat := [190, 243, 121, 1]
def a15 : List Nat := [71, 223, 11]
def b15 : List Nat := [232, 255, 58, 260]
theorem unit15_0 : window 271 0 7 f15 g15 a15 b15 = true := by decide
def f16 : List Nat := [143, 1]
def g16 : List Nat := [1]
def a16 : List Nat := []
def b16 : List Nat := [1]
theorem unit16_0 : window 271 0 1 f16 g16 a16 b16 = true := by decide
def f17 : List Nat := [185, 1]
def g17 : List Nat := [1]
def a17 : List Nat := []
def b17 : List Nat := [1]
theorem unit17_0 : window 271 0 1 f17 g17 a17 b17 = true := by decide
def f18 : List Nat := [12, 1]
def g18 : List Nat := [1]
def a18 : List Nat := []
def b18 : List Nat := [1]
theorem unit18_0 : window 1009 0 1 f18 g18 a18 b18 = true := by decide
def f19 : List Nat := [855, 1]
def g19 : List Nat := [1]
def a19 : List Nat := []
def b19 : List Nat := [1]
theorem unit19_0 : window 1009 0 1 f19 g19 a19 b19 = true := by decide
def f20 : List Nat := [113, 143, 1]
def g20 : List Nat := [593, 1]
def a20 : List Nat := [318]
def b20 : List Nat := [831, 691]
theorem unit20_0 : window 1009 0 3 f20 g20 a20 b20 = true := by decide
def f21 : List Nat := [417, 1]
def g21 : List Nat := [1]
def a21 : List Nat := []
def b21 : List Nat := [1]
theorem unit21_0 : window 1009 0 1 f21 g21 a21 b21 = true := by decide
def f22 : List Nat := [396, 1]
def g22 : List Nat := [1]
def a22 : List Nat := []
def b22 : List Nat := [1]
theorem unit22_0 : window 1009 0 1 f22 g22 a22 b22 = true := by decide
def f23 : List Nat := [765, 274, 1]
def g23 : List Nat := [159, 1]
def a23 : List Nat := [998]
def b23 : List Nat := [256, 11]
theorem unit23_0 : window 1009 0 3 f23 g23 a23 b23 = true := by decide
def f24 : List Nat := [958, 1]
def g24 : List Nat := [1]
def a24 : List Nat := []
def b24 : List Nat := [1]
theorem unit24_0 : window 1009 0 1 f24 g24 a24 b24 = true := by decide
def f25 : List Nat := [380, 257, 1]
def g25 : List Nat := [414, 1]
def a25 : List Nat := [970]
def b25 : List Nat := [940, 39]
theorem unit25_0 : window 1009 0 3 f25 g25 a25 b25 = true := by decide
def f26 : List Nat := [30, 1]
def g26 : List Nat := [1]
def a26 : List Nat := []
def b26 : List Nat := [1]
theorem unit26_0 : window 1009 0 1 f26 g26 a26 b26 = true := by decide
def f27 : List Nat := [896, 534, 1]
def g27 : List Nat := [689, 1]
def a27 : List Nat := [894]
def b27 : List Nat := [337, 115]
theorem unit27_0 : window 1009 0 3 f27 g27 a27 b27 = true := by decide
def f28 : List Nat := [756, 373, 1]
def g28 : List Nat := [831, 1]
def a28 : List Nat := [21]
def b28 : List Nat := [537, 988]
theorem unit28_0 : window 1009 0 3 f28 g28 a28 b28 = true := by decide
def f29 : List Nat := [746, 468, 1]
def g29 : List Nat := [363, 1]
def a29 : List Nat := [28]
def b29 : List Nat := [87, 981]
theorem unit29_0 : window 1009 0 3 f29 g29 a29 b29 = true := by decide
def f30 : List Nat := [352, 1]
def g30 : List Nat := [1]
def a30 : List Nat := []
def b30 : List Nat := [1]
theorem unit30_0 : window 1009 0 1 f30 g30 a30 b30 = true := by decide
def f31 : List Nat := [486, 1]
def g31 : List Nat := [1]
def a31 : List Nat := []
def b31 : List Nat := [1]
theorem unit31_0 : window 1009 0 1 f31 g31 a31 b31 = true := by decide
def f32 : List Nat := [207, 911, 1]
def g32 : List Nat := [351, 1]
def a32 : List Nat := [630]
def b32 : List Nat := [350, 379]
theorem unit32_0 : window 1009 0 3 f32 g32 a32 b32 = true := by decide
def f33 : List Nat := [637, 846, 428, 1]
def g33 : List Nat := [593, 875, 1]
def a33 : List Nat := [460, 464]
def b33 : List Nat := [212, 103, 545]
theorem unit33_0 : window 1009 0 5 f33 g33 a33 b33 = true := by decide
def f34 : List Nat := [669, 1]
def g34 : List Nat := [1]
def a34 : List Nat := []
def b34 : List Nat := [1]
theorem unit34_0 : window 1009 0 1 f34 g34 a34 b34 = true := by decide
def f35 : List Nat := [816, 1]
def g35 : List Nat := [1]
def a35 : List Nat := []
def b35 : List Nat := [1]
theorem unit35_0 : window 1009 0 1 f35 g35 a35 b35 = true := by decide
def f36 : List Nat := [574, 1]
def g36 : List Nat := [1]
def a36 : List Nat := []
def b36 : List Nat := [1]
theorem unit36_0 : window 1009 0 1 f36 g36 a36 b36 = true := by decide
end RKCert.Portable.SDIRK9ThirdDoubleFifthMatches
end
