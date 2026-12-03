module

public import RKCert.ReviewedNative.SDIRK8FiveSuffixUndetected
public import RKCert.ReviewedNative.SDIRK8SevenNodalCircuit
public import RKCert.ReviewedNative.GradedPathHeightPairAt
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Seven
open ShiftedWords CubicReads RearRead GradedPathHeight GradedPathHeight.Profile IntegerPolyRootReplay
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}
variable {D : Profile (edgeMatrix A g) b 7}

theorem suffix_sites (o : HasOrder 8 A b) (w : s≤10) (low : A.IsLowerTriangular) (nz : g≠0)
    (hd : ∀ i,A i i=g) (tail : Fin 5→Fin s) (sing : ∀ j,D.Alone (7-j.val) (tail j)) :
    eval d42 g=0 ∧ ∀ j,(carrierScale:K)*nodes A (tail j)=ordinary g j := by
  obtain ⟨rt,twice,p,r,t⟩:=reflected_1234_fit o w low nz hd (sing 4) (sing 3) (sing 2) (sing 1) (sing 0)
  have sink:=top_sink D (cover_full o w low nz hd D) (sing 0).2.1
  have z0 : 1-nodes A (tail 0)=g:=by rw [(sink_data o w low g nz hd sink).2];ring
  have z2 : 1-nodes A (tail 2)=2*(1-nodes A (tail 1))-g:=by
    dsimp only [rearShift] at twice
    linear_combination twice
  have all (j : Fin 5) : (carrierScale:K)*(1-nodes A (tail j))=eval (clockNum j) g:=by
    have cases : ∀ j : Fin 5,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4:=by decide
    rcases cases j with rfl|rfl|rfl|rfl|rfl
    · rw [z0,node0_read]
    · exact p
    · rw [node2_read g (1-nodes A (tail 1)) p,z2]
    · exact r
    · exact t
  refine ⟨rt,fun j=>?_⟩
  dsimp only [ordinary]
  linear_combination -(all j)

omit [CharZero K] in
theorem support_seven {z u v k l : Fin s} (source : D.Alone 0 z) (one : D.PairAt 1 u v)
    (two : D.PairAt 2 k l) (tail : Fin 5→Fin s) (sing : ∀ j,D.Alone (7-j.val) (tail j))
    (early : b z=0 ∧ b u=0 ∧ b v=0) :
    ∀ i,b i≠0 → i=k ∨ i=l ∨ ∃ j,i=tail j := by
  intro i live
  have act:=D.output i live
  have lim:=D.bound i act
  by_cases zero : D.level i=0
  · exact False.elim (live ((congrArg b (source.2.2 i act zero)).trans early.1))
  by_cases first : D.level i=1
  · rcases one.cover i act first with hit|hit
    · exact False.elim (live ((congrArg b hit).trans early.2.1))
    · exact False.elim (live ((congrArg b hit).trans early.2.2))
  by_cases second : D.level i=2
  · exact (two.cover i act second).elim Or.inl (fun h=>Or.inr (Or.inl h))
  let j : Fin 5:=⟨7-D.level i,by omega⟩
  exact Or.inr (Or.inr ⟨j,(sing j).2.2 i act (by change D.level i=7-(7-D.level i);omega)⟩)

omit [CharZero K] in
theorem scale_cubic_roots {x : K} (nz : g≠0) (eq : x^3-6*g*x^2+3*g^2*x+4*g^3=0) :
    OmittedCubicNorm.cubic (x/g)=0 := by
  dsimp [OmittedCubicNorm.cubic]
  field_simp [nz]
  linear_combination eq

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Seven
