module

public import RKCert.ReviewedNative.SDIRK8MiddleSignalLive
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.QuadraticKernel
open ThreeCoordinateKernel Polynomial
variable {K : Type*} [Field K]

noncomputable def fromCoeffs : List K→Polynomial K
  | []=>0
  | a::p=>C a+X*fromCoeffs p

theorem degree_cap (p : List K) : (fromCoeffs p).natDegree≤p.length-1 := by
  induction p with
  | nil=>simp [fromCoeffs]
  | cons a p ih=>
    cases p with
    | nil=>simp [fromCoeffs]
    | cons b s=>
      rw [fromCoeffs,natDegree_C_add]
      apply (natDegree_mul_le ..).trans
      rw [natDegree_X]
      simp only [List.length_cons] at ih ⊢
      omega

def coefficients (g : K) (p : Triple K) : List K :=
  [-2*p.c,-4*g*p.b+5*p.c,-2*g^2*p.a+10*g*p.b-4*p.c,2*g^2*p.a-4*g*p.b+p.c]

noncomputable def fibrePoly (g x : K) := fromCoeffs (coefficients g (signal g (profile g x)))

theorem read_fibre (g x y : K) : (fibrePoly g x).eval y=rawCubic g x y := by
  simp only [fibrePoly,coefficients,fromCoeffs,eval_add,eval_mul,eval_C,eval_X,eval_zero]
  change _=dot (signal g (profile g x)) (profile g y)
  let p:=signal g (profile g x)
  change _=p.a*(2*g^2*y^2*(y-1))+p.b*(-2*g*y*(2*y-1)*(y-2))+p.c*((y-1)^2*(y-2))
  dsimp only [p]
  ring

noncomputable def candidates (g x : K) : Finset K := by
  classical exact (fibrePoly g x).roots.toFinset

theorem candidates_card (g x : K) : (candidates g x).card≤3 := by
  classical
  refine (Polynomial.card_le_degree_of_subset_roots (p:=fibrePoly g x)
    (Z:=(fibrePoly g x).roots.toFinset) (fun _ h=>Multiset.mem_toFinset.mp h)).trans ?_
  exact degree_cap (coefficients g (signal g (profile g x)))

variable [CharZero K]

theorem fibre_nonzero {g : K} (ng : g≠0) (x : K) : fibrePoly g x≠0 := by
  obtain ⟨y,n⟩:=not_identical ng x
  intro z
  apply n
  rw [←read_fibre,z,eval_zero]

theorem mem_candidates {g : K} (ng : g≠0) (x y : K) :
    y∈candidates g x ↔ rawCubic g x y=0 := by
  classical
  rw [candidates,Multiset.mem_toFinset,Polynomial.mem_roots (fibre_nonzero ng x),Polynomial.IsRoot,read_fibre]

end RKResearch.Certified.Graded.DepthEight.QuadraticKernel
