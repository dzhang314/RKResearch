module

public import RKCert.ReviewedNative.RingFlagReplay
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! The five exceptional prime tableaux assembled by the Chinese remainder
theorem. One proof checks all actual rooted conditions in the product. -/
namespace RKResearch.Certified.DIRK12BooleSeventeenPrimeCRT

open RKResearch RingFlagReplay FiniteRootedTree
open scoped Matrix
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

-- BEGIN GENERATED CRT DATA
abbrev M : Nat := 14583127
abbrev K := ZMod M

def rows : Array (Array Nat) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[10329715, 10329715, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[2835608, 6481390, 2835608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[10329715, 6076303, 6076303, 10329715, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 7638781, 9027650, 7638781, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[12908768, 13178826, 1296278, 13178826, 12908768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[12314642, 7453593, 12314647, 972205, 5833241, 7291574, 2430521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[9387888, 5833251, 6197829, 5416590, 3691354, 455723, 7662652, 12395658, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[10462815, 0, 3364150, 7045756, 2592556, 6944346, 13771851, 13456600, 5555477, 0, 0, 0, 0, 0, 0, 0, 0], #[6712288, 12158882, 872185, 5718735, 10808146, 8705806, 8073174, 12013644, 407335, 0, 0, 0, 0, 0, 0, 0, 0], #[9052514, 2708024, 9294656, 13472603, 14193097, 3820144, 7868675, 12469267, 2080332, 8389248, 11116652, 0, 0, 0, 0, 0, 0], #[1684127, 11900429, 10119680, 6511530, 11964878, 14351295, 1235280, 11988026, 9670582, 8630977, 958894, 6404466, 0, 0, 0, 0, 0], #[12015058, 13238012, 3508434, 332921, 529328, 5311647, 9452969, 96460, 3800220, 4596988, 6696894, 9193860, 2909107, 0, 0, 0, 0], #[1350455, 5911820, 6461832, 8650644, 13700482, 13507393, 5235462, 5399449, 11861497, 5954645, 14444794, 4687691, 14237578, 4122387, 0, 0, 0], #[4190290, 6429275, 2062527, 13169571, 2658022, 7039295, 14342101, 2129884, 5785720, 12307553, 7282901, 10234210, 10640751, 7595725, 3599064, 0, 0], #[3740263, 742728, 5368921, 7346688, 8666510, 10322485, 214963, 14076272, 3839721, 795755, 6858844, 12796441, 3739914, 13764512, 0, 3269291, 0], #[810059, 5597648, 7578829, 7731413, 3859379, 8380807, 7372844, 1069592, 6932381, 6085489, 5516563, 12010514, 10056511, 9809148, 11063802, 12790038, 0]]

def weights : Array Nat := #[12416166, 0, 0, 0, 0, 12437648, 0, 11982307, 1544025, 9080114, 9544869, 13912067, 8935501, 14442593, 14021543, 3901512, 4446672]

def clocks : Array Nat := #[0, 6076303, 12152606, 3645782, 9722085, 9722085, 4861042, 7291564, 4861043, 7137687, 6966450, 7921402, 13349390, 13444240, 7385000, 8044546, 1]

def sizes : Array Nat := #[0, 0, 0, 1, 2, 3, 5, 8, 11, 13, 14, 15]

def pivots : Array (Array Nat) := #[#[], #[], #[], #[1], #[1, 2], #[1, 2, 3], #[1, 2, 3, 4, 6], #[1, 2, 3, 4, 5, 6, 7, 8], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]

def basisRows : Array (Array (Array Nat)) := #[#[], #[], #[], #[#[0, 1, 14583119, 3, 6249907, 0, 14583095, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 1, 0, 14583124, 2083313, 0, 14582935, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 3645781, 10416521, 0, 14583107, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 1, 0, 0, 6249907, 0, 14582455, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 4166606, 0, 14582987, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 6249907, 0, 14582967, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 1, 0, 0, 0, 11457356, 12606539, 6698169, 13124246, 14030423, 3892683, 360454, 4883566], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 0, 6474674, 7149810, 2061394, 6021495, 4501185, 12015778, 2419806, 4569874], #[0, 0, 0, 0, 0, 0, 0, 0, 1, 9748277, 5733454, 7265140, 6704004, 10574459, 7001432, 6654176, 5331249]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 7810095, 9751170, 13405124, 980828, 13591104], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3334006, 1092821, 8631989, 2280267, 2049578], #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7829378, 11327951, 6164519, 4720041, 3756067], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 8352963, 12762207, 400712, 5370797, 12445154], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 12343846, 5332381, 4343384, 772118, 1340037], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1374936, 5072329, 2004764, 13329980, 12495634]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4315814, 8620711, 9319088], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 344878, 10948530, 46802], #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 10833454, 2434944, 9145167], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 8916392, 12320748, 12105446], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5482559, 4482362, 11496306], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 12268438, 11974638, 6017245], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1350224, 9436614, 7543552], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8650389, 11426841, 13447276]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5847502, 9628780], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2119303, 4243220], #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 8906130, 12215469], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 265338, 4343088], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3527886, 7271144], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 10176907, 13711009], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 7645285, 7649787], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 6264214, 11202055], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 11630103, 1056518]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5405394], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 6011788], #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2311745], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 12463998], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1734134], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 7311018], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 8007250], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4540977], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 9707130], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4732404]]]

def defect : K := 3228965
def defectInv : K := 11376936
-- END GENERATED CRT DATA

def packet : Packet 17 K where
  a i j := (rows.getD i.val #[]).getD j.val 0
  b i := weights.getD i.val 0
  clock i := clocks.getD i.val 0
  size k := sizes.getD k 0
  pivot k i := ⟨((pivots.getD k #[]).getD i.val 0)%17, Nat.mod_lt _ (by decide)⟩
  basis k i j := ((basisRows.getD k #[]).getD i.val #[]).getD j.val 0

def blockA (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkA packet d)
def blockC (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkC packet d)
def blockS (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkSilent packet d)
def blockP (d e : Nat) : Bool :=
  (List.finRange (packet.size d)).all fun i =>
    (List.finRange (packet.size e)).all (checkProduct packet d e i)

theorem node_checked : checkNode packet=true := by decide +kernel
private theorem sil0 : blockS 0=true := by decide +kernel
private theorem sil1 : blockS 1=true := by decide +kernel
private theorem sil2 : blockS 2=true := by decide +kernel
private theorem sil3 : blockS 3=true := by decide +kernel
private theorem sil4 : blockS 4=true := by decide +kernel
private theorem sil5 : blockS 5=true := by decide +kernel
private theorem sil6 : blockS 6=true := by decide +kernel
private theorem sil7 : blockS 7=true := by decide +kernel
private theorem sil8 : blockS 8=true := by decide +kernel
private theorem sil9 : blockS 9=true := by decide +kernel
private theorem sil10 : blockS 10=true := by decide +kernel
private theorem sil11 : blockS 11=true := by decide +kernel
private theorem silBlock (k : Nat) (hk : k<12) : blockS k=true := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sil0
  · exact sil1
  · exact sil2
  · exact sil3
  · exact sil4
  · exact sil5
  · exact sil6
  · exact sil7
  · exact sil8
  · exact sil9
  · exact sil10
  · exact sil11
private theorem pri0 : checkPrimitive packet 0=true := by decide +kernel
private theorem pri1 : checkPrimitive packet 1=true := by decide +kernel
private theorem pri2 : checkPrimitive packet 2=true := by decide +kernel
private theorem pri3 : checkPrimitive packet 3=true := by decide +kernel
private theorem pri4 : checkPrimitive packet 4=true := by decide +kernel
private theorem pri5 : checkPrimitive packet 5=true := by decide +kernel
private theorem pri6 : checkPrimitive packet 6=true := by decide +kernel
private theorem pri7 : checkPrimitive packet 7=true := by decide +kernel
private theorem pri8 : checkPrimitive packet 8=true := by decide +kernel
private theorem pri9 : checkPrimitive packet 9=true := by decide +kernel
private theorem pri10 : checkPrimitive packet 10=true := by decide +kernel
private theorem priBlock (k : Nat) (hk : k<11) : checkPrimitive packet k=true := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pri0
  · exact pri1
  · exact pri2
  · exact pri3
  · exact pri4
  · exact pri5
  · exact pri6
  · exact pri7
  · exact pri8
  · exact pri9
  · exact pri10
private theorem sca0 : checkScalar packet 0=true := by decide +kernel
private theorem sca1 : checkScalar packet 1=true := by decide +kernel
private theorem sca2 : checkScalar packet 2=true := by decide +kernel
private theorem sca3 : checkScalar packet 3=true := by decide +kernel
private theorem sca4 : checkScalar packet 4=true := by decide +kernel
private theorem sca5 : checkScalar packet 5=true := by decide +kernel
private theorem sca6 : checkScalar packet 6=true := by decide +kernel
private theorem sca7 : checkScalar packet 7=true := by decide +kernel
private theorem sca8 : checkScalar packet 8=true := by decide +kernel
private theorem sca9 : checkScalar packet 9=true := by decide +kernel
private theorem sca10 : checkScalar packet 10=true := by decide +kernel
private theorem sca11 : checkScalar packet 11=true := by decide +kernel
private theorem scaBlock (k : Nat) (hk : k<12) : checkScalar packet k=true := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sca0
  · exact sca1
  · exact sca2
  · exact sca3
  · exact sca4
  · exact sca5
  · exact sca6
  · exact sca7
  · exact sca8
  · exact sca9
  · exact sca10
  · exact sca11

theorem silent_checked (k : Nat) (h : k<12) (i : Fin (packet.size k)) :
    checkSilent packet k i=true :=
  List.all_eq_true.mp (silBlock k h) i (List.mem_finRange i)

theorem primitive_checked (k : Nat) (h : k+1<12) :
    checkPrimitive packet k=true := priBlock k (by omega)

theorem scalar_receipt (k : Nat) (h : k<12) :
    checkScalar packet k=true := scaBlock k h
theorem actA0 : blockA 0=true := by decide +kernel
theorem actC0 : blockC 0=true := by decide +kernel
theorem actA1 : blockA 1=true := by decide +kernel
theorem actC1 : blockC 1=true := by decide +kernel
theorem actA2 : blockA 2=true := by decide +kernel
theorem actC2 : blockC 2=true := by decide +kernel
theorem actA3 : blockA 3=true := by decide +kernel
theorem actC3 : blockC 3=true := by decide +kernel
theorem actA4 : blockA 4=true := by decide +kernel
theorem actC4 : blockC 4=true := by decide +kernel
theorem actA5 : blockA 5=true := by decide +kernel
theorem actC5 : blockC 5=true := by decide +kernel

theorem actA6 : blockA 6=true := by decide +kernel
theorem actC6 : blockC 6=true := by decide +kernel
theorem actA7 : blockA 7=true := by decide +kernel
theorem actC7 : blockC 7=true := by decide +kernel
theorem actA8 : blockA 8=true := by decide +kernel
theorem actC8 : blockC 8=true := by decide +kernel
theorem actA9 : blockA 9=true := by decide +kernel
theorem actC9 : blockC 9=true := by decide +kernel
theorem actA10 : blockA 10=true := by decide +kernel
theorem actC10 : blockC 10=true := by decide +kernel

private theorem prod0_0 : blockP 0 0=true := by decide +kernel
private theorem prod0_1 : blockP 0 1=true := by decide +kernel
private theorem prod0_2 : blockP 0 2=true := by decide +kernel
private theorem prod0_3 : blockP 0 3=true := by decide +kernel
private theorem prod0_4 : blockP 0 4=true := by decide +kernel
private theorem prod0_5 : blockP 0 5=true := by decide +kernel
private theorem prod0_6 : blockP 0 6=true := by decide +kernel
private theorem prod0_7 : blockP 0 7=true := by decide +kernel
private theorem prod0_8 : blockP 0 8=true := by decide +kernel
private theorem prod0_9 : blockP 0 9=true := by decide +kernel
private theorem prod0_10 : blockP 0 10=true := by decide +kernel
private theorem prod0_11 : blockP 0 11=true := by decide +kernel
private theorem prod1_1 : blockP 1 1=true := by decide +kernel
private theorem prod1_2 : blockP 1 2=true := by decide +kernel
private theorem prod1_3 : blockP 1 3=true := by decide +kernel
private theorem prod1_4 : blockP 1 4=true := by decide +kernel
private theorem prod1_5 : blockP 1 5=true := by decide +kernel
private theorem prod1_6 : blockP 1 6=true := by decide +kernel
private theorem prod1_7 : blockP 1 7=true := by decide +kernel
private theorem prod1_8 : blockP 1 8=true := by decide +kernel
private theorem prod1_9 : blockP 1 9=true := by decide +kernel
private theorem prod1_10 : blockP 1 10=true := by decide +kernel
private theorem prod2_2 : blockP 2 2=true := by decide +kernel
private theorem prod2_3 : blockP 2 3=true := by decide +kernel
private theorem prod2_4 : blockP 2 4=true := by decide +kernel
private theorem prod2_5 : blockP 2 5=true := by decide +kernel
private theorem prod2_6 : blockP 2 6=true := by decide +kernel
private theorem prod2_7 : blockP 2 7=true := by decide +kernel
private theorem prod2_8 : blockP 2 8=true := by decide +kernel
private theorem prod2_9 : blockP 2 9=true := by decide +kernel
private theorem prod3_3 : blockP 3 3=true := by decide +kernel
private theorem prod3_4 : blockP 3 4=true := by decide +kernel
private theorem prod3_5 : blockP 3 5=true := by decide +kernel
private theorem prod3_6 : blockP 3 6=true := by decide +kernel
private theorem prod3_7 : blockP 3 7=true := by decide +kernel
private theorem prod3_8 : blockP 3 8=true := by decide +kernel
private theorem prod4_4 : blockP 4 4=true := by decide +kernel
private theorem prod4_5 : blockP 4 5=true := by decide +kernel
private theorem prod4_6 : blockP 4 6=true := by decide +kernel
private theorem prod4_7 : blockP 4 7=true := by decide +kernel
private theorem prod5_5 : blockP 5 5=true := by decide +kernel
private theorem prod5_6 : blockP 5 6=true := by decide +kernel

private theorem p_ordered (d e : Nat) (dh : d+e<12) (hle : d≤e) :
    blockP d e=true := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 ∨ e=10 ∨ e=11 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prod0_0
    · exact prod0_1
    · exact prod0_2
    · exact prod0_3
    · exact prod0_4
    · exact prod0_5
    · exact prod0_6
    · exact prod0_7
    · exact prod0_8
    · exact prod0_9
    · exact prod0_10
    · exact prod0_11
  · rcases (show e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 ∨ e=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prod1_1
    · exact prod1_2
    · exact prod1_3
    · exact prod1_4
    · exact prod1_5
    · exact prod1_6
    · exact prod1_7
    · exact prod1_8
    · exact prod1_9
    · exact prod1_10
  · rcases (show e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prod2_2
    · exact prod2_3
    · exact prod2_4
    · exact prod2_5
    · exact prod2_6
    · exact prod2_7
    · exact prod2_8
    · exact prod2_9
  · rcases (show e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prod3_3
    · exact prod3_4
    · exact prod3_5
    · exact prod3_6
    · exact prod3_7
    · exact prod3_8
  · rcases (show e=4 ∨ e=5 ∨ e=6 ∨ e=7 by omega) with rfl|rfl|rfl|rfl
    · exact prod4_4
    · exact prod4_5
    · exact prod4_6
    · exact prod4_7
  · rcases (show e=5 ∨ e=6 by omega) with rfl|rfl
    · exact prod5_5
    · exact prod5_6

private theorem ordered_products (d e : Nat) (h : d+e<12) (hle : d≤e)
    (i : Fin (packet.size d)) (j : Fin (packet.size e)) :
    checkProduct packet d e i j=true := by
  have h1 := p_ordered d e h hle
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 i (List.mem_finRange i))
    j (List.mem_finRange j)

theorem product_receipt (d e : Nat) (h : d+e<12)
    (i : Fin (packet.size d)) (j : Fin (packet.size e)) :
    checkProduct packet d e i j=true := by
  by_cases le : d≤e
  · exact ordered_products d e h le i j
  · have h1 := ordered_products e d (by omega) (by omega) j i
    unfold checkProduct at h1 ⊢
    rw [Nat.add_comm d e,mul_comm]
    exact h1

private theorem actionA (k : Nat) (hk : k+1<12) (i : Fin (packet.size k)) :
    checkA packet k i=true := by
  have h : blockA k=true := by
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact actA0
    · exact actA1
    · exact actA2
    · exact actA3
    · exact actA4
    · exact actA5
    · exact actA6
    · exact actA7
    · exact actA8
    · exact actA9
    · exact actA10
  exact List.all_eq_true.mp h i (List.mem_finRange i)

private theorem actionC (k : Nat) (hk : k+1<12) (i : Fin (packet.size k)) :
    checkC packet k i=true := by
  have h : blockC k=true := by
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact actC0
    · exact actC1
    · exact actC2
    · exact actC3
    · exact actC4
    · exact actC5
    · exact actC6
    · exact actC7
    · exact actC8
    · exact actC9
    · exact actC10
  exact List.all_eq_true.mp h i (List.mem_finRange i)


theorem receipts : Receipts 12 packet where
  node := node_checked
  stepA := actionA
  stepC := actionC
  product := product_receipt
  primitive := primitive_checked
  silent := silent_checked
  scalar := scalar_receipt

theorem modulus_eq : M = 13 * 17 * 19 * 23 * 151 := by decide +kernel
theorem first_diag : matrix packet 0 0 = 0 := by decide +kernel
theorem second_diag : (24:K) * matrix packet 1 1 = 1 := by decide +kernel
theorem bush_residual : bushResidual packet 12 = defect := by decide +kernel
theorem defect_inverse : defect * defectInv = 1 := by decide +kernel

theorem rooted_defect :
    ((bushyTree 13).factorial:K) * (packet.b ⬝ᵥ Φ (bushyTree 13) (matrix packet)) - 1 = defect := by
  rw [←bush_residual, Φ_bushyTree]
  change (13:K) * (packet.b ⬝ᵥ (Graded.nodes (matrix packet))^12) - 1 =
    (13:K) * output packet (packet.clock^12) - 1
  rw [output_eq, node_eq receipts, Graded.row_apply]

theorem paid : HasOrder 12 (matrix packet) packet.b := order receipts

def Exact (R : Type*) [CommRing R] : Prop :=
  ∃ (U : Matrix (Fin 17) (Fin 17) R) (w : Fin 17→R),
    U.IsLowerTriangular ∧ U 0 0 = 0 ∧ (24:R) * U 1 1 = 1 ∧
    HasOrder 12 U w ∧ ¬HasOrder 13 U w

/-- The same CRT literal specializes to every nonzero coefficient ring whose
characteristic divides the squarefree exceptional modulus. -/
theorem exactOverDivisor (R : Type*) [CommRing R] [Nontrivial R]
    (n : Nat) [CharP R n] (h : n ∣ M) : Exact R := by
  let f : K →+* R := ZMod.castHom h R
  refine ⟨(matrix packet).map f, f ∘ packet.b, ?_, ?_, ?_, paid.map f, ?_⟩
  · intro i j h
    change f (matrix packet i j) = 0
    rw [lower packet h, map_zero]
  · change f (matrix packet 0 0) = 0
    rw [first_diag, map_zero]
  · change (24:R) * f (matrix packet 1 1) = 1
    simpa only [map_mul,map_one,map_ofNat] using congrArg f second_diag
  · intro h
    have hbad := congrArg f rooted_defect
    simp only [map_sub,map_one,map_mul,map_natCast,RingHom.map_dotProduct,map_Φ] at hbad
    have rooted := h (bushyTree 13) (by decide +kernel)
    rw [rooted,sub_self] at hbad
    have bad := congrArg f defect_inverse
    simp only [map_mul,map_one,←hbad,zero_mul] at bad
    exact zero_ne_one bad

end RKResearch.Certified.DIRK12BooleSeventeenPrimeCRT

#print axioms RKResearch.Certified.DIRK12BooleSeventeenPrimeCRT.exactOverDivisor
