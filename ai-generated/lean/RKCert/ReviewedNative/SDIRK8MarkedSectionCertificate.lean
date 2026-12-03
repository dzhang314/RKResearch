module

public import RKCert.ReviewedNative.SDIRK8MarkedFixedSection
public import RKCert.ReviewedNative.SDIRK8MiddlePhysicalCubic

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open Polynomial MarkedCell CenteredRead IntegerPolyRootReplay LostHead

variable {K : Type*} [Field K]

noncomputable def nine (u : ℕ→ZP) (g : K) :=
  QuadraticKernel.fromCoeffs [IntegerPolyRootReplay.eval (u 0) g,IntegerPolyRootReplay.eval (u 1) g,IntegerPolyRootReplay.eval (u 2) g,IntegerPolyRootReplay.eval (u 3) g,IntegerPolyRootReplay.eval (u 4) g,IntegerPolyRootReplay.eval (u 5) g,IntegerPolyRootReplay.eval (u 6) g,IntegerPolyRootReplay.eval (u 7) g,IntegerPolyRootReplay.eval (u 8) g,IntegerPolyRootReplay.eval (u 9) g]

theorem nine_read (u : ℕ→ZP) (g y : K) : (nine u g).eval y=hor10 y (values g u) := by
  simp only [nine,QuadraticKernel.fromCoeffs,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,mul_zero,add_zero,hor10,values]

theorem nine_degree (u : ℕ→ZP) (g : K) : (nine u g).natDegree≤9 :=
  QuadraticKernel.degree_cap _

variable [CharZero K]

/-- Ten true integer point identities identify the entire degree-nine
gate in the opposite ratio. No leading-degree equality is presumed. -/
theorem fit_gate (j : Placement) (a : ℤ) (u : ℕ→ZP) (g : K)
    (pt : ∀i : Fin 10,Packing.read g (gateAt j a ((i:ℕ):ℤ))=
      IntegerPolyRootReplay.eval (fix10 ((i:ℕ):ℤ) u) g) :
    ∀y : K,marked j g (a:K) y=hor10 y (values g u) := by
  have he : other j g (a:K)=nine u g:=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : Fin 10=>((i:ℕ):K))
      (Nat.cast_injective.comp Fin.val_injective)
    · intro i
      rw [other_read,nine_read]
      simpa only [Int.cast_natCast] using ((read_gateAt j a ((i:ℕ):ℤ) g).symm.trans
        ((pt i).trans (reads10 _ _ _)))
    · simpa only [Fintype.card_fin] using Nat.lt_succ_of_le
        (max_le (cut_degrees j g (a:K)).2 (nine_degree u g))
  intro y
  rw [←other_read,he,nine_read]

/-- One tested original section with a nonzero original Bézout target
and a full leading cubic suffices for a nonzero padded projection. -/
theorem good_section (j : Placement) (k : ℤ) (g : K) (p a b : ℕ→ZP) (r : ZP)
    (nz : IntegerPolyRootReplay.eval r g*IntegerPolyRootReplay.eval (lin k 3) g≠0)
    (read : ∀y : K,marked j g (k:K) y=hor10 y (values g p))
    (paid : ∀y : K,hor4 y (values g (lin k))*hor9 y (values g a)+
      hor10 y (values g p)*hor3 y (values g b)=IntegerPolyRootReplay.eval r g) :
    (projection j g).eval (k:K)≠0 := by
  have n:=mul_ne_zero_iff.mp nz
  have hc : (first g (k:K)).coeff 3≠0:=(third_coeff g k).symm ▸ n.2
  have hf : first g (k:K)≠0:=fun e=>hc (by rw [e,coeff_zero])
  have bnd:=cut_degrees j g (k:K)
  have deg:=le_antisymm bnd.1 (le_natDegree_of_ne_zero hc)
  rw [specialize]
  apply PaddedProjection.section_unit hf deg bnd.2 n.1
    (hor9 X (fun i=>C (IntegerPolyRootReplay.eval (a i) g))) (hor3 X (fun i=>C (IntegerPolyRootReplay.eval (b i) g)))
  let : Infinite K:=Infinite.of_injective (fun n : ℕ=>(n:K)) Nat.cast_injective
  apply Polynomial.funext
  intro y
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,first_panel,other_read,read,hor9,hor3,
    Polynomial.eval_X]
  exact paid y

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
