module

public import RKCert.ReviewedNative.RingFlagReplay
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace RKResearch.Certified.DIRK11ThirteenF331
open RKResearch RingFlagReplay FiniteRootedTree
open scoped Matrix

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

abbrev K := ZMod 331

-- BEGIN GENERATED F331 DATA
def rows : Array (Array Nat) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[89, 89, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[37, 179, 319, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[311, 110, 16, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[314, 0, 236, 290, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[293, 325, 0, 150, 315, 102, 0, 0, 0, 0, 0, 0, 0], #[16, 285, 206, 235, 154, 227, 0, 0, 0, 0, 0, 0, 0], #[131, 224, 173, 330, 289, 213, 134, 57, 0, 0, 0, 0, 0], #[256, 0, 271, 212, 6, 202, 300, 200, 0, 0, 0, 0, 0], #[186, 0, 21, 325, 110, 39, 17, 4, 173, 293, 0, 0, 0], #[296, 0, 35, 312, 107, 230, 58, 326, 193, 62, 174, 0, 0], #[114, 0, 157, 36, 33, 221, 109, 194, 64, 228, 250, 304, 0], #[256, 0, 314, 271, 92, 161, 253, 21, 76, 233, 196, 114, 0]]

def weights : Array Nat := #[264, 0, 0, 0, 297, 0, 0, 0, 71, 227, 74, 137, 255]

def clocks : Array Nat := #[0, 178, 204, 142, 178, 192, 130, 227, 123, 175, 138, 55, 1]

def sizes : Array Nat := #[0, 0, 0, 1, 2, 3, 5, 7, 9, 10, 11]

def pivots : Array (Array Nat) := #[#[], #[], #[], #[1], #[1, 2], #[1, 2, 3], #[1, 2, 3, 4, 5], #[1, 2, 3, 4, 5, 6, 7], #[1, 2, 3, 4, 5, 6, 7, 8, 9], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10], #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]

def basisRows : Array (Array (Array Nat)) := #[#[], #[], #[], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 143, 0, 257, 205, 225, 0, 0, 0, 0, 0]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 282, 302, 175, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 185, 122, 292, 0, 0, 0, 0, 0]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 205, 207, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 191, 259, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 79, 41, 44, 286, 295, 283, 181], #[0, 0, 0, 0, 0, 1, 302, 129, 0, 0, 0, 0, 0]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 153, 304, 43, 77, 317], #[0, 0, 0, 1, 0, 0, 0, 0, 46, 245, 186, 233, 78], #[0, 0, 0, 0, 1, 0, 0, 0, 210, 62, 2, 174, 261], #[0, 0, 0, 0, 0, 1, 0, 0, 267, 206, 101, 50, 21], #[0, 0, 0, 0, 0, 0, 1, 0, 177, 144, 212, 141, 185], #[0, 0, 0, 0, 0, 0, 0, 1, 107, 59, 188, 175, 239]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 91, 214, 291], #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 105, 108, 128], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 54, 82, 260]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 69, 137], #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 68, 154], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 156, 245], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 158, 129]], #[#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 287], #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 14], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 138], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 271], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 41]]]
-- END GENERATED F331 DATA

def packet : Packet 13 K where
  a i j := (rows.getD i.val #[]).getD j.val 0
  b i := weights.getD i.val 0
  clock i := clocks.getD i.val 0
  size k := sizes.getD k 0
  pivot k i := ⟨((pivots.getD k #[]).getD i.val 0)%13, Nat.mod_lt _ (by decide)⟩
  basis k i j := ((basisRows.getD k #[]).getD i.val #[]).getD j.val 0

def blockA (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkA packet d)
def blockC (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkC packet d)
def blockS (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkSilent packet d)
def blockP (d e : Nat) : Bool :=
  (List.finRange (packet.size d)).all fun i =>
    (List.finRange (packet.size e)).all (checkProduct packet d e i)
def productDegree (d : Nat) : Bool := (List.range (11-d)).all (blockP d)

private theorem a_checks : (List.range 10).all blockA = true := by decide +kernel
private theorem c_checks : (List.range 10).all blockC = true := by decide +kernel
private theorem s_checks : (List.range 11).all blockS = true := by decide +kernel
private theorem prim_checks : (List.range 10).all (checkPrimitive packet) = true := by decide +kernel
private theorem scalar_checks : (List.range 11).all (checkScalar packet) = true := by decide +kernel

private theorem products0 : productDegree 0 = true := by decide +kernel
private theorem products1 : productDegree 1 = true := by decide +kernel
private theorem products2 : productDegree 2 = true := by decide +kernel
private theorem products3 : productDegree 3 = true := by decide +kernel
private theorem products4 : productDegree 4 = true := by decide +kernel
private theorem products5 : productDegree 5 = true := by decide +kernel
private theorem products6 : productDegree 6 = true := by decide +kernel
private theorem products7 : productDegree 7 = true := by decide +kernel
private theorem products8 : productDegree 8 = true := by decide +kernel
private theorem products9 : productDegree 9 = true := by decide +kernel
private theorem products10 : productDegree 10 = true := by decide +kernel

private theorem product_check (d : Nat) (h : d < 11) : productDegree d = true := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact products0
  · exact products1
  · exact products2
  · exact products3
  · exact products4
  · exact products5
  · exact products6
  · exact products7
  · exact products8
  · exact products9
  · exact products10

theorem receipts : Receipts 11 packet where
  node := by decide +kernel
  stepA := fun k hk i =>
    List.all_eq_true.mp (List.all_eq_true.mp a_checks k (List.mem_range.mpr (by omega)))
      i (List.mem_finRange i)
  stepC := fun k hk i =>
    List.all_eq_true.mp (List.all_eq_true.mp c_checks k (List.mem_range.mpr (by omega)))
      i (List.mem_finRange i)
  product := by
    intro d e he i j
    have hp := List.all_eq_true.mp (product_check d (by omega)) e (List.mem_range.mpr (by omega))
    exact List.all_eq_true.mp (List.all_eq_true.mp hp i (List.mem_finRange i))
      j (List.mem_finRange j)
  primitive := fun k hk => List.all_eq_true.mp prim_checks k (List.mem_range.mpr (by omega))
  silent := fun k hk i =>
    List.all_eq_true.mp (List.all_eq_true.mp s_checks k (List.mem_range.mpr hk))
      i (List.mem_finRange i)
  scalar := fun k hk => List.all_eq_true.mp scalar_checks k (List.mem_range.mpr hk)

theorem paid : HasOrder 11 (matrix packet) packet.b := order receipts
theorem first_diag : matrix packet 0 0 = 0 := by decide +kernel
theorem second_diag : (212:K) * matrix packet 1 1 = 1 := by decide +kernel
theorem bush_residual : bushResidual packet 11 = (125:K) := by decide +kernel

theorem rooted_defect :
    ((bushyTree 12).factorial:K) * (packet.b ⬝ᵥ Φ (bushyTree 12) (matrix packet)) - 1 = 125 := by
  rw [←bush_residual, Φ_bushyTree]
  change (12:K) * (packet.b ⬝ᵥ (Graded.nodes (matrix packet))^11) - 1 =
    (12:K) * output packet (packet.clock^11) - 1
  rw [output_eq, node_eq receipts, Graded.row_apply]

/-- The literal width-13 tableau works over every nonzero commutative
coefficient ring of characteristic 331. -/
theorem exact_over_char331 (R : Type*) [CommRing R] [Nontrivial R] [CharP R 331] :
    ∃ (A : Matrix (Fin 13) (Fin 13) R) (b : Fin 13→R),
      A.IsLowerTriangular ∧ A 0 0 = 0 ∧ (212:R) * A 1 1 = 1 ∧
      HasOrder 11 A b ∧ ¬ HasOrder 12 A b := by
  let f : K →+* R := ZMod.castHom (by decide) R
  refine ⟨(matrix packet).map f, f ∘ packet.b, ?_, ?_, ?_, paid.map f, ?_⟩
  · intro i j h
    change f (matrix packet i j) = 0
    rw [lower packet h, map_zero]
  · change f (matrix packet 0 0) = 0
    rw [first_diag, map_zero]
  · change (212:R) * f (matrix packet 1 1) = 1
    simpa only [map_mul, map_one, map_ofNat] using congrArg f second_diag
  · intro h
    have hbad := congrArg f rooted_defect
    simp only [map_sub, map_one, map_mul, map_natCast, RingHom.map_dotProduct, map_Φ] at hbad
    have rooted := h (bushyTree 12) (by decide +kernel)
    rw [rooted, sub_self] at hbad
    have bad := congrArg f (show (125:K)*143=1 by decide +kernel)
    simp only [map_mul, map_one, ←hbad, zero_mul] at bad
    exact zero_ne_one bad

end RKResearch.Certified.DIRK11ThirteenF331

#print axioms RKResearch.Certified.DIRK11ThirteenF331.exact_over_char331
