module

public import HeadReplay
public import RawRows

/-! Portable binding and summation lemmas for the actual rational front slice. -/

@[expose] public section
namespace ERK12Native.RawFold
open HeadReplay

def frontEntry (i j : Nat) : Int := atC (rows[i]?.getD []) j

def frontCheck : Bool := (List.range 9).all fun i => (List.range 9).all fun j =>
  (⟨(raw i).terms[j]?.getD zpair,(raw i).den⟩ : Reading).eqCheck
     ⟨([frontEntry i j],[]),1920⟩

theorem front_checked : frontCheck=true := by decide +kernel

theorem front_same (i j : Nat) (hi : i<9) (hj : j<9) :
    (⟨(raw i).terms[j]?.getD zpair,(raw i).den⟩ : Reading).eqCheck
     ⟨([frontEntry i j],[]),1920⟩=true := by
  exact List.all_eq_true.mp
    (List.all_eq_true.mp front_checked i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)

private theorem zero_sum (xs : List Nat) : (xs.map (fun _=>(0:Int))).sum=0 := by
  induction xs <;> simp [*]

theorem dot_padded (n : Nat) (a b : List Int) (ha : a.length≤n) (hb : b.length≤n) :
    HeadReplay.dot a b =
      ((List.range n).map fun j=>atC a j*atC b j).sum := by
  induction n generalizing a b with
  | zero =>
    have h0 : a=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ha)
    subst a
    cases b <;> rfl
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons]
    cases a with
    | nil => simp [HeadReplay.dot,atC,Function.comp_def,zero_sum]
    | cons a as =>
      cases b with
      | nil => simp [HeadReplay.dot,atC,Function.comp_def,zero_sum]
      | cons b bs =>
        simp only [HeadReplay.dot, List.zipWith_cons_cons,List.sum_cons,atC,
          List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
          Function.comp_def]
        exact congrArg (fun x:Int=>a*b+x) (ih as bs (by simpa using ha) (by simpa using hb))

theorem rows_len : rows.length=9 := by decide +kernel

theorem row_bound (i : Nat) (hi : i<9) : (rows[i]?.getD []).length≤9 := by
  have H : (List.range 9).all (fun j=>decide ((rows[j]?.getD []).length≤9))=true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H i (List.mem_range.mpr hi))

theorem prof_len (t : SourceBudget.Tree) : (prof t).length=9 := by
  induction t with
  | leaf => simp [prof]
  | join a b ha hb => simp [prof, List.length_zipWith, ha,rows_len]

theorem prof_leaf_at (i : Nat) (hi : i<9) : atC (prof .leaf) i=1 := by
  change ((List.replicate 9 (1:Int))[i]?).getD 0=1
  rw [List.getElem?_replicate,if_pos hi]
  rfl

theorem prof_join_at (a b : SourceBudget.Tree) (i : Nat) (hi : i<9) :
    atC (prof (.join a b)) i =
      atC (prof a) i * HeadReplay.dot (rows[i]?.getD []) (prof b) := by
  have hpa : i<(prof a).length := by rw [prof_len]; exact hi
  have hpr : i<rows.length := by rw [rows_len]; exact hi
  simp only [prof,atC,List.getElem?_zipWith,List.getElem?_map,
    List.getElem?_eq_getElem hpa,List.getElem?_eq_getElem hpr,Option.map_some,Option.getD_some]

end ERK12Native.RawFold

#print axioms ERK12Native.RawFold.front_same
#print axioms ERK12Native.RawFold.dot_padded
