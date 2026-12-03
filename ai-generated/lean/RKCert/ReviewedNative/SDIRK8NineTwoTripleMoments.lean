module

public import RKCert.ReviewedNative.SDIRK8NineOriginalTripleGrids
public import RKCert.ReviewedNative.SDIRK8NineDelayedSixNodes
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine
open GradedPathHeight ShiftedWords RearRead CubicReads DepthEight.ShortFace
open scoped Matrix
variable {K : Type*} [Field K]

namespace ThreeClocks
def grid (a d g u : K) : List K := [a,a+d,a+2*d,1-g-2*u,1-g-u,1-g]
def gridMoment (a d g u : K) (k : ℕ) := ScaledNodalQuadrature.read 1
  (fun j=>(ScaledNodalQuadrature.weight j:K)) (grid a d g u) k

theorem homogeneous_read (S : K) (xs : List K) (f : ℕ→K) (k : ℕ) :
    ScaledNodalQuadrature.read S f (xs.map (fun x=>S*x)) k=
      S^xs.length*ScaledNodalQuadrature.read 1 f xs k := by
  induction xs generalizing k with
  | nil=>simp [ScaledNodalQuadrature.read]
  | cons x xs ih=>
    simp only [List.map_cons,List.length_cons,ScaledNodalQuadrature.read,ih,pow_succ,one_mul]
    ring

structure MomentPair (a d g u : K) : Prop where
  zero : gridMoment a d g u 0=0
  one : gridMoment a d g u 1=0

theorem of_nodal {g t u a b c : K} (h : Reads g t u a b c) (live : rawD g t u≠0)
    (prog : c=2*b-a) (paid : ∀k≤1,nodal g t u k=0) : MomentPair a (b-a) g u := by
  let S:=rawD g t u
  have mid : a+(b-a)=b:=by ring
  have last : a+2*(b-a)=c:=by rw [prog];ring
  have xs : six g t u=(grid a (b-a) g u).map (fun q=>S*q) := by
    simp only [six,grid,List.map_cons,List.map_nil,mid,last,h.first,h.middle,h.last,S]
    rw [mul_comm a,mul_comm b,mul_comm c]
  have exact' (k : ℕ) (lim : k≤1) : gridMoment a (b-a) g u k=0 := by
    have e:=paid k lim
    unfold nodal at e
    rw [xs,homogeneous_read] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ live)
  exact ⟨exact' 0 (by decide),exact' 1 (by decide)⟩

end ThreeClocks
namespace Frame
variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_front_moments (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0)
    (undetected : b*D2 A=0) : ∃d : K,
      (F.t=g ∧ ThreeClocks.MomentPair (2*g) d g F.u) ∨
      (F.t=2*g ∧ ThreeClocks.MomentPair g d g F.u) := by
  obtain ⟨live,reads⟩:=F.front_delayed_clocks o ng h lost
  obtain ⟨prog,phase⟩:=F.lost_front_grid o lo ng hd h lost
  have pp:=ThreeClocks.of_nodal reads live prog (F.delayed_six_nodal o lo ng hd h lost undetected)
  refine ⟨nodes A (F.spine.node 5)-nodes A (F.spine.node 4),?_⟩
  rcases phase with ⟨sh,st⟩|⟨sh,st⟩
  · exact Or.inl ⟨sh,Eq.mp (congrArg (fun a=>ThreeClocks.MomentPair a _ g F.u) st) pp⟩
  · exact Or.inr ⟨sh,Eq.mp (congrArg (fun a=>ThreeClocks.MomentPair a _ g F.u) st) pp⟩

end Frame
end RKResearch.Certified.Graded.DepthNine
