module

public import RKCert.ReviewedNative.SDIRK8CutProjectA
public import RKCert.ReviewedNative.SDIRK8CutProjectB
public import RKCert.ReviewedNative.SDIRK8CutProjectC

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord
open GradedPathHeight ShiftedWords

structure Layout where
  a : ℕ
  k : ℕ
  l : ℕ
  d : ℕ
deriving DecidableEq

def layouts : List Layout := [⟨1,2,3,4⟩,⟨1,2,3,5⟩,⟨1,2,3,6⟩,⟨1,2,4,5⟩,⟨1,2,4,6⟩,⟨1,2,5,6⟩,⟨1,3,4,5⟩,⟨1,3,4,6⟩,⟨1,3,5,6⟩,⟨1,4,5,6⟩,⟨2,3,4,5⟩,⟨2,3,4,6⟩,⟨2,3,5,6⟩,⟨2,4,5,6⟩,⟨3,4,5,6⟩]

private theorem mem_layout {a k l d : ℕ} (ea : 0<a) (ab : a<k) (bc : k<l) (cd : l<d) (de : d<7) :
    (⟨a,k,l,d⟩ : Layout)∈layouts := by
  have enum : ∀ a k l d : Fin 7,0<a.val → a.val<k.val → k.val<l.val → l.val<d.val →
      (⟨a.val,k.val,l.val,d.val⟩ : Layout)∈layouts := by decide
  exact enum ⟨a,by omega⟩ ⟨k,by omega⟩ ⟨l,by omega⟩ ⟨d,de⟩ ea ab bc cd

variable {K : Type*} [Field K] [CharZero K]

theorem projection_at_legal (g x y z w : K) (q : Layout) (m : q∈layouts)
    (rows : FiveCuts g q.a q.k q.l q.d x y z w) : projection g q.a q.k q.l q.d=0 := by
  simp only [layouts,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at1234 g x y z w rows
  · exact at1235 g x y z w rows
  · exact at1236 g x y z w rows
  · exact at1245 g x y z w rows
  · exact at1246 g x y z w rows
  · exact at1256 g x y z w rows
  · exact at1345 g x y z w rows
  · exact at1346 g x y z w rows
  · exact at1356 g x y z w rows
  · exact at1456 g x y z w rows
  · exact at2345 g x y z w rows
  · exact at2346 g x y z w rows
  · exact at2356 g x y z w rows
  · exact at2456 g x y z w rows
  · exact at3456 g x y z w rows

theorem true_finite_projection {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I K} {b : I→K}
    (ho : HasOrder 8 A b) (width : Fintype.card I≤10) (g : K)
    (noEight : ∀ j,¬ Steps (edgeMatrix A g) b 8 j) :
    L g≠0 ∧ ∃ q∈layouts,projection g q.a q.k q.l q.d=0 := by
  obtain ⟨nz,a,k,l,d,ia,ik,il,id,ea,ab,bc,cd,de,rows⟩ := exists_five_cut_rows ho width g noEight
  have mem := mem_layout ea ab bc cd de
  exact ⟨nz,⟨a,k,l,d⟩,mem,projection_at_legal g _ _ _ _ _ mem rows⟩

end RKResearch.Certified.Graded.IntegralWord
