module

public import RKCert.ReviewedNative.RowAnnihilator

@[expose] public section

/-! # An unchanged clock fibre descends through a one-rank paid clock step -/
namespace RKResearch.Certified.Graded.Reverse
open Module

noncomputable section
variable {ι K : Type*} [Fintype ι] [Field K]
variable {U V : Submodule K (ι → K)} {c v : ι → K} {a : K}

/-- If a diagonal raises the smaller space at most one grade, that
grade costs one dimension, and the larger space still escapes that
diagonal, an eigenvector in the larger space was already in the smaller
space. Over an arbitrary field, with no RK or positivity hypothesis. -/
theorem clock_eigen_drops_one_rank
    (inc : U≤V) (atMost : U.map (diag c)≤V)
    (gap : finrank K V=finrank K U+1)
    (escape : ¬V.map (diag c)≤V)
    (vIn : v∈V) (eigen : diag c v=a • v) :
    v∈U := by
  let L := annih V
  let Z := L ⊔ L.map (diag c)
  have lift : L.map (diag c)≤annih U :=
    annih_map_diag (Submodule.map_le_iff_le_comap.mp atMost)
  have cite : Z≤annih U := sup_le (annih_antitone inc) lift
  have escapeL : ¬L.map (diag c)≤L := by
    intro stable
    apply escape
    have flip := annih_map_diag (Submodule.map_le_iff_le_comap.mp stable)
    simpa only [L,annih_annih] using flip
  have strict : L<Z := lt_of_le_of_ne le_sup_left
    (fun e => escapeL (le_sup_right.trans e.ge))
  have bigger := Submodule.finrank_lt_finrank_of_lt strict
  have rankU := finrank_annih U
  have rankV := finrank_annih V
  have e : Z=annih U := by
    apply Submodule.eq_of_le_of_finrank_le cite
    change finrank K (annih V)<finrank K Z at bigger
    omega
  rw [←annih_annih U,←e]
  apply mem_annih.mpr
  intro r hr
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hr
  have zeroX : row x v=0 := mem_annih.mp hx v vIn
  have zeroY : row y v=0 := mem_annih.mp hy v vIn
  have mulY : row (diag c y) v=0 := by
    rw [row_diag,eigen,map_smul,zeroY,smul_zero]
  calc
    row v (x+diag c y) = row (x+diag c y) v := by
      rw [row_apply,row_apply,dotProduct_comm]
    _ = row x v+row (diag c y) v := by simp only [row_apply,add_dotProduct]
    _ = 0 := by rw [zeroX,mulY,add_zero]

#print axioms clock_eigen_drops_one_rank

end
end RKResearch.Certified.Graded.Reverse
