module

public import Init

set_option maxRecDepth 32768

/-! Joint mass, fourth reading and two-fifth Gram units in the complete carrier fields. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSignedRegularSecondCollision
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [613, 1]
def g0 : List Nat := [954]
def a0 : List Nat := []
def b0 : List Nat := [532]
theorem unit0_0 : window 1009 0 1 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [648, 1]
def g1 : List Nat := [702]
def a1 : List Nat := []
def b1 : List Nat := [516]
theorem unit1_0 : window 1009 0 1 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [663, 1]
def g2 : List Nat := [367]
def a2 : List Nat := []
def b2 : List Nat := [11]
theorem unit2_0 : window 1009 0 1 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [692, 473, 506, 33, 581, 228, 592, 258, 115, 547, 53, 1]
def g3 : List Nat := [950, 184, 825, 757, 160, 980, 1003, 835, 177, 352, 494]
def a3 : List Nat := [394, 629, 870, 269, 321, 46, 210, 484, 385, 238]
def b3 : List Nat := [226, 997, 303, 336, 955, 349, 808, 925, 469, 108, 359]
theorem unit3_0 : window 1009 0 8 f3 g3 a3 b3 = true := by decide
theorem unit3_8 : window 1009 8 8 f3 g3 a3 b3 = true := by decide
theorem unit3_16 : window 1009 16 5 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [50, 266, 573, 132, 423, 530, 5, 869, 100, 503, 635, 675, 848, 838, 217, 620, 168, 357, 366, 744, 289, 888, 1005, 245, 1]
def g4 : List Nat := [260, 340, 677, 57, 24, 720, 874, 154, 660, 727, 108, 163, 68, 97, 42, 573, 535, 106, 672, 615, 624, 611, 726, 638]
def a4 : List Nat := [300, 56, 269, 199, 933, 847, 751, 598, 431, 799, 803, 459, 262, 845, 346, 946, 326, 471, 63, 2, 797, 427, 330]
def b4 : List Nat := [994, 90, 622, 396, 904, 151, 699, 272, 100, 344, 664, 113, 637, 467, 382, 63, 476, 847, 319, 106, 59, 715, 124, 417]
theorem unit4_0 : window 1009 0 8 f4 g4 a4 b4 = true := by decide
theorem unit4_8 : window 1009 8 8 f4 g4 a4 b4 = true := by decide
theorem unit4_16 : window 1009 16 8 f4 g4 a4 b4 = true := by decide
theorem unit4_24 : window 1009 24 8 f4 g4 a4 b4 = true := by decide
theorem unit4_32 : window 1009 32 8 f4 g4 a4 b4 = true := by decide
theorem unit4_40 : window 1009 40 7 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [675420, 1]
def g5 : List Nat := [668397]
def a5 : List Nat := []
def b5 : List Nat := [634238]
theorem unit5_0 : window 786433 0 1 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [588975, 601013, 626850, 439016, 304594, 670118, 670219, 439526, 698519, 50726, 604322, 25091, 482859, 20689, 486900, 404675, 755617, 785873, 227957, 274739, 502810, 552505, 74982, 663294, 70685, 310656, 88517, 365370, 126064, 488492, 121790, 334913, 768034, 748641, 298755, 359139, 672784, 1]
def g6 : List Nat := [697021, 559913, 169965, 157206, 391050, 343953, 333532, 406497, 217683, 514738, 54801, 121352, 633089, 593737, 316315, 113766, 546110, 38093, 81977, 283696, 723194, 77179, 58522, 320924, 578562, 617853, 518232, 173981, 701149, 204645, 388605, 752125, 44337, 604887, 450706, 40791, 481247]
def a6 : List Nat := [109178, 584860, 576067, 478874, 365363, 58581, 777199, 327803, 775142, 103628, 713453, 329546, 157260, 282184, 187973, 413922, 9815, 665326, 625863, 685379, 308016, 381569, 295504, 762646, 22739, 221841, 187427, 258587, 87407, 26300, 688238, 557045, 433427, 562224, 139421, 756407]
def b6 : List Nat := [520177, 325321, 781759, 403968, 458778, 225125, 308044, 94316, 519169, 571762, 34056, 43697, 460506, 223372, 573022, 676523, 130723, 735555, 625201, 177035, 617956, 721659, 619434, 736274, 282993, 5897, 148068, 160174, 169597, 668715, 734167, 26502, 462295, 234966, 481871, 328021, 321674]
theorem unit6_0 : window 786433 0 8 f6 g6 a6 b6 = true := by decide
theorem unit6_8 : window 786433 8 8 f6 g6 a6 b6 = true := by decide
theorem unit6_16 : window 786433 16 8 f6 g6 a6 b6 = true := by decide
theorem unit6_24 : window 786433 24 8 f6 g6 a6 b6 = true := by decide
theorem unit6_32 : window 786433 32 8 f6 g6 a6 b6 = true := by decide
theorem unit6_40 : window 786433 40 8 f6 g6 a6 b6 = true := by decide
theorem unit6_48 : window 786433 48 8 f6 g6 a6 b6 = true := by decide
theorem unit6_56 : window 786433 56 8 f6 g6 a6 b6 = true := by decide
theorem unit6_64 : window 786433 64 8 f6 g6 a6 b6 = true := by decide
theorem unit6_72 : window 786433 72 1 f6 g6 a6 b6 = true := by decide
theorem carrierSize : 1152-1114=38 ∧ (1+1+1+11+24 : Nat)=1+37 := by decide
end RKCert.Portable.SDIRK9ThirdSignedRegularSecondCollision
end
