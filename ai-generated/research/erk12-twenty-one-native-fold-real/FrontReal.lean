module

public import FrontInt
public import PhysicalFold
public import PhysicalSource
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! From the exact stock integer head to the actual real head stage vectors. -/

@[expose] public section
namespace ERK12Native.RawFold
open RKResearch PhysicalSource SourceBudget HeadReplay Finset
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 13000

def firstTag (i : Fin 9) : Fin 29 := ⟨i.val,i.isLt.trans (by decide : 9<29)⟩
noncomputable def AFront (v s : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j=>rawA v s (firstTag i) (firstTag j)

theorem AFront_read (v s : ℝ) (i j : Fin 9) :
    AFront v s i j=(frontEntry i.val j.val:ℝ)/1920 := by
  have ha : (0:ℝ)<((raw i.val).den:ℝ) := by
    exact_mod_cast (raw_den i.val (firstTag i).isLt)
  have he := Reading.eqSound v s ha.ne' (by norm_num : ((1920:Int):ℝ)≠0)
    (front_same i.val j.val i.isLt j.isLt)
  change AFront v s i j=(⟨([frontEntry i.val j.val],[]),1920⟩:Reading).value v s at he
  rw [he]
  change ((frontEntry i.val j.val:ℝ)+v*0+s*0)/1920=_
  ring

private theorem fin_to_list (n : Nat) (f : Nat→ℝ) :
    (∑ i : Fin n,f i.val)=((List.range n).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ,List.range_succ,List.map_append,
      List.sum_append,List.map_singleton,List.sum_singleton,ih]

private theorem cast_sum (xs : List Int) : (xs.sum:ℝ)=(xs.map (fun i : Int=>(i:ℝ))).sum := by
  induction xs <;> simp [*]

theorem dot_real (a b : List Int) (ha : a.length≤9) (hb : b.length≤9) :
    (HeadReplay.dot a b:ℝ) = ∑ i : Fin 9,(atC a i.val:ℝ)*(atC b i.val:ℝ) := by
  rw [dot_padded 9 a b ha hb,cast_sum,fin_to_list 9 (fun j =>(atC a j:ℝ)*(atC b j:ℝ))]
  simp only [List.map_map,Function.comp_def,Int.cast_mul]

theorem forest_real (t : Tree) :
    forestNat t = (reviewed t).forestFactorial.val := by
  induction t <;>
    simp [forestNat,reviewed,FiniteRootedTree.forestFactorial,PNat.mul_coe, *]

theorem scale_real (t : Tree) : (rowScale t:ℝ)=(1920:ℝ)^(t.size-1) := by
  simp [rowScale]

theorem phys_front_prof (v s : ℝ) (t : Tree) (i : Fin 9) :
    (atC (prof t) i.val:ℝ) =
      (rowScale t:ℝ)*Φ (reviewed t) (AFront v s) i := by
  induction t generalizing i with
  | leaf => simp [prof_leaf_at _ i.isLt,reviewed,Φ,rowScale]
  | join a b ha hb =>
    have posA := size_pos a
    have posB := size_pos b
    have hm : (Tree.join a b).size-1=(a.size-1)+(b.size-1)+1 := by
      simp only [size_join]
      omega
    rw [prof_join_at a b _ i.isLt,Int.cast_mul,ha i, dot_real _ _ (row_bound _ i.isLt)
      (by rw [prof_len]),reviewed,Φ,Pi.mul_apply]
    have hs : (∑ j : Fin 9,(atC (rows[i.val]?.getD []) j.val:ℝ)*(atC (prof b) j.val:ℝ)) =
        (1920:ℝ)*(rowScale b:ℝ)*
          ((AFront v s) *ᵥ Φ (reviewed b) (AFront v s)) i := by
      rw [Matrix.mulVec_apply_eq_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hb j,AFront_read]
      simp only [frontEntry]
      ring
    rw [hs,scale_real,scale_real,scale_real,hm,pow_add,pow_succ]
    ring

theorem dec_bounds (j : Nat) : (decoder[j]?.getD []).length≤9 := by
  by_cases hj : j<5
  · have h : (List.range 5).all (fun j=>decide ((decoder[j]?.getD []).length≤9))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))
  · have hn : decoder.length≤j := by
      have : decoder.length=5 := by decide
      omega
    rw [List.getElem?_eq_none hn]
    simp

noncomputable def decCoeff (v s : ℝ) (t : Tree) (j : Nat) : ℝ :=
    ∑ i : Fin 9,((atC (decoder[j]?.getD []) i.val:ℝ)/2)*Φ (reviewed t) (AFront v s) i

noncomputable def rho (v s : ℝ) (t : Tree) (j : Nat) : ℝ :=
    (if j+1=t.size then nom t else 0)-decCoeff v s t j

theorem source_real (v s : ℝ) (t : Tree) (j : Nat) :
    (HeadReplay.source t j:ℝ)=(den t:ℝ)*rho v s t j := by
  have hF : (forestNat t:ℝ)≠0 := by
    exact_mod_cast (Nat.ne_of_gt (forest_pos t))
  have hd : (HeadReplay.dot (decoder[j]?.getD []) (prof t):ℝ)
      =2*(rowScale t:ℝ)*decCoeff v s t j := by
    rw [dot_real _ _ (dec_bounds _) (by rw [prof_len]),decCoeff,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [phys_front_prof]
    ring
  unfold HeadReplay.source HeadReplay.den rho
  rw [Int.cast_sub,Int.cast_mul,hd]
  have hz : (Int.ofNat (forestNat t):ℝ)=(forestNat t:ℝ) := by simp
  rw [Int.cast_mul,Int.cast_mul,hz]
  simp only [nom,←forest_real]
  split <;> push_cast <;> field_simp <;> ring

end ERK12Native.RawFold

#print axioms ERK12Native.RawFold.phys_front_prof
#print axioms ERK12Native.RawFold.source_real
