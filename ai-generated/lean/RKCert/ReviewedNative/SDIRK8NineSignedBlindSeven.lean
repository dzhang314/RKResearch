module

public import RKCert.ReviewedNative.SDIRK8NineCompleteLostClocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! With the signed head lost and two opposite weights actually zero, seven
original site factors kill ordinary reflected quadrature. The beta factor
retains the other, genuinely possible second-defect-zero case. -/
namespace RKResearch.Certified.MarkedQuadrature
open ScaledNodalQuadrature
open scoped BigOperators
variable {I K : Type*} [Fintype I] [Field K]

theorem Paid.nodal_list {b q c : I→K} (p : Paid b c q) (xs : List K) (len : xs.length≤7)
    (support : ∀i,b i≠0→c i∈xs) : ScaledNodalQuadrature.read 1 (fun j=>(weight j:K)) xs 0=0 := by
  rw [read_agrees xs 0 (h:=MarkedQuadrature.moment (fun i=>840*b i) c)
    (fun j _ hi=>(p.mass j (by omega)).symm),read_moments]
  apply Finset.sum_eq_zero
  intro i _
  by_cases z : b i=0
  · simp [z]
  · have hit : 1*c i∈xs:=by simpa only [one_mul] using support i z
    rw [prodAt_zero _ _ hit,mul_zero]

end RKResearch.Certified.MarkedQuadrature

namespace RKResearch.Certified.Graded.DepthNine
open GradedPathHeight ShiftedWords RearRead CubicReads MarkedQuadrature
open scoped Matrix
variable {K : Type*} [Field K]

namespace SignedNodal

def five (g t u : K) : List K := [g,g+t,g+2*t,g+3*t,1-g-2*u]
def seven (g t u a m : K) : List K := m::(2*m-a)::five g t u
def read7 (g t u a m : K) :=
  ScaledNodalQuadrature.read 1 (fun j=>(ScaledNodalQuadrature.weight j:K)) (seven g t u a m) 0
def beta (g u : K) := g^2+2*g*u-u^2

theorem support {b c : Fin 10→K} {g t u : K} (shape : ThreeClocks.LostTen c g t u)
    (silent8 : b 8=0) (silent9 : b 9=0) (i : Fin 10) (bi : b i≠0) : c i ∈ seven g t u (c 4) (c 5) := by
  have rep : c 4 ∈ seven g t u (c 4) (c 5):=by
    rcases shape.phase with ⟨t0,a0⟩|⟨_,a0⟩
    · have dup : c 4=g+t:=by rw [a0,t0];ring
      simp [seven,five,dup]
    · simp [seven,five,a0]
  fin_cases i
  · change c 0 ∈ seven g t u (c 4) (c 5)
    rw [congrFun shape.coordinates 0]
    simp [ThreeClocks.ten,seven,five]
  · change c 1 ∈ seven g t u (c 4) (c 5)
    rw [congrFun shape.coordinates 1]
    simp [ThreeClocks.ten,seven,five]
  · change c 2 ∈ seven g t u (c 4) (c 5)
    rw [congrFun shape.coordinates 2]
    simp [ThreeClocks.ten,seven,five]
  · change c 3 ∈ seven g t u (c 4) (c 5)
    rw [congrFun shape.coordinates 3]
    simp [ThreeClocks.ten,seven,five]
  · exact rep
  · simp [seven]
  · change c 6 ∈ seven g t u (c 4) (c 5)
    rw [congrFun shape.coordinates 6]
    simp [ThreeClocks.ten,seven]
  · change c 7 ∈ seven g t u (c 4) (c 5)
    rw [congrFun shape.coordinates 7]
    simp [ThreeClocks.ten,seven,five]
  · exact (bi silent8).elim
  · exact (bi silent9).elim

end SignedNodal

namespace Frame
variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem rear_undetected_nodal (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.rearHead (F.spine.node 6)=0)
    (undetected : b*D2 A=0) :
    let c:=(1-nodes A) ∘ F.rearSites
    SignedNodal.beta g F.t*SignedNodal.read7 g F.u F.t (c 4) (c 5)=0 := by
  let c:=(1-nodes A) ∘ F.rearSites
  by_cases beta : SignedNodal.beta g F.t=0
  · simp only [beta,zero_mul]
  · obtain ⟨first,second⟩:=F.two_zero_weights_of_undetected ng beta undetected
    let e:=Equiv.ofBijective F.rearSites ⟨F.rearChain.inj,F.rearChain.onto⟩
    have pay:=((ordinary_quadratic_paid o).reflect).relabel e
    have z:=pay.nodal_list (SignedNodal.seven g F.u F.t (c 4) (c 5)) (by change 7≤7;decide)
      (SignedNodal.support (b:=b ∘ F.rearSites) (F.lost_rear_ten o lo ng hd h lost) second first)
    exact mul_eq_zero_of_right _ z

end Frame
end RKResearch.Certified.Graded.DepthNine
