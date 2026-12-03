module

public import RKCert.ReviewedNative.SDIRK8NineReflectedTriplet
public import RKCert.ReviewedNative.SDIRK8NineMissingDefectSupport
public import RKCert.ReviewedNative.ScaledNodalQuadrature
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine
open GradedPathHeight ShiftedWords RearRead CubicReads DepthEight.ShortFace
open scoped Matrix
variable {K : Type*} [Field K]

namespace ThreeClocks
def six (g t u : K) : List K :=
  let d:=rawD g t u
  [stamp0 g t u,stamp1 g t u,stamp2 g t u,d*(1-g-2*u),d*(1-g-u),d*(1-g)]

def nodal (g t u : K) (k : ℕ) :=
  ScaledNodalQuadrature.read (rawD g t u) (fun j=>(ScaledNodalQuadrature.weight j:K)) (six g t u) k

end ThreeClocks

namespace Frame
variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Each individual nonzero quadrature weight lies at one of these six
homogeneous clocks. No distinctness assumption or weight division. -/
theorem delayed_six_support (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0)
    (undetected : b*D2 A=0) {i : Fin s} (bi : b i≠0) :
    rawD g F.t F.u*nodes A i ∈ ThreeClocks.six g F.t F.u := by
  obtain ⟨j,rfl⟩:=F.all i
  obtain ⟨z₀,z₁,z₂,z₃⟩:=F.front_four_silent o lo ng hd h lost undetected
  have r:=(F.front_delayed_clocks o ng h lost).2
  have last : nodes A (F.spine.node 9)=1-g:=
    (sink_data o F.width.le lo g ng hd (top_sink F.cover (cover_full o F.width.le lo ng hd F.cover)
      (F.alone 9).2.1)).2
  have next : nodes A (F.spine.node 8)=1-g-F.u:=by unfold Frame.u rearShift;ring
  have other : nodes A (F.spine.node 7)=1-g-2*F.u:=by
    have q:=h.rear_clock
    change 1-g-nodes A (F.spine.node 7)=2*F.u at q
    linear_combination -q
  simp only [ThreeClocks.six,List.mem_cons,List.not_mem_nil,or_false]
  fin_cases j
  · exact (bi z₀).elim
  · exact (bi z₁).elim
  · exact (bi z₂).elim
  · exact (bi z₃).elim
  · exact Or.inl ((mul_comm _ _).trans r.first.symm)
  · exact Or.inr (Or.inl ((mul_comm _ _).trans r.middle.symm))
  · exact Or.inr (Or.inr (Or.inl ((mul_comm _ _).trans r.last.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg _ other))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg _ next)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg _ last)))))

theorem delayed_six_nodal (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0)
    (undetected : b*D2 A=0) (k : ℕ) (lim : k≤1) : ThreeClocks.nodal g F.t F.u k=0 := by
  let S:=rawD g F.t F.u
  let xs:=ThreeClocks.six g F.t F.u
  have sz : k+xs.length<8:=by change k+6<8;omega
  change ScaledNodalQuadrature.read S _ xs k=0
  rw [ScaledNodalQuadrature.read_quadrature o.hasQuadratureOrder S xs k sz]
  apply Finset.sum_eq_zero
  intro i _
  by_cases bz : b i=0
  · rw [bz,mul_zero,zero_mul,zero_mul]
  · rw [ScaledNodalQuadrature.prodAt_zero S _ (F.delayed_six_support o lo ng hd h lost undetected bz),mul_zero]

end Frame
end RKResearch.Certified.Graded.DepthNine
