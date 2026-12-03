module

public import RKCert.ReviewedNative.SDIRK8ShortFaceForms
public import RKCert.ReviewedNative.SDIRK8MarkedSectionCertificate

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open Polynomial QuadraticKernel MarkedProjection LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

noncomputable def section4 (u : ℕ→ZP) (g : K) :=
  fromCoeffs [IntegerPolyRootReplay.eval (u 0) g,IntegerPolyRootReplay.eval (u 1) g,
    IntegerPolyRootReplay.eval (u 2) g,IntegerPolyRootReplay.eval (u 3) g]

theorem section4_read (u : ℕ→ZP) (g y : K) : (section4 u g).eval y=hor4 y (values g u) := by
  simp only [section4,fromCoeffs,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    mul_zero,add_zero,hor4,values]

theorem section4_degree (u : ℕ→ZP) (g : K) : (section4 u g).natDegree≤3 := degree_cap _

theorem form_degree (p : ℕ→K[X]) (h : ∀i,(p i).natDegree≤3) : (form p).natDegree≤9 := by
  have q (i j : ℕ) : (p i*p j).natDegree≤6:=(natDegree_mul_le ..).trans (Nat.add_le_add (h i) (h j))
  have s (i j k l : ℕ) : (p i*p j-p k*p l).natDegree≤6:=
    (natDegree_sub_le ..).trans (max_le (q i j) (q k l))
  exact (natDegree_sub_le ..).trans (max_le
    ((natDegree_mul_le ..).trans (Nat.add_le_add (h 2) (s 0 5 1 7)))
    ((natDegree_mul_le ..).trans (Nat.add_le_add (s 0 4 1 6) (h 3))))

noncomputable def sectionForm (P : Chart) (g : K) := form (fun i=>section4 (P i) g)
theorem section_read (P : Chart) (g y : K) : (sectionForm P g).eval y=form (input P g y) := by
  simp only [sectionForm,form,formWith,Polynomial.eval_sub,Polynomial.eval_mul,section4_read,input]

def gateAtPoint (P : Chart) (a : ℤ) := formWith Expr.times Expr.minus (fun i=>.atom (fix4 a (P i)))

theorem point_read (P : Chart) (a : ℤ) (g : K) :
    read g (gateAtPoint P a)=form (input P g (a:K)) := by
  simp only [gateAtPoint,formWith,Packing.read,reads4,form,input]

variable [CharZero K]
/-- There are at most three powers of the free ratio per column.
Ten integer interpolation points suffice even on a degree drop. -/
theorem fit_form (P : Chart) (u : ℕ→ZP) (g : K)
    (pts : ∀i : Fin 10,read g (gateAtPoint P ((i:ℕ):ℤ))=IntegerPolyRootReplay.eval (fix10 ((i:ℕ):ℤ) u) g) :
    ∀y : K,form (input P g y)=hor10 y (values g u) := by
  have he : sectionForm P g=nine u g:=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : Fin 10=>((i:ℕ):K))
      (Nat.cast_injective.comp Fin.val_injective)
    · intro i
      rw [section_read,nine_read]
      simpa only [Int.cast_natCast] using ((point_read P ((i:ℕ):ℤ) g).symm.trans
        ((pts i).trans (reads10 _ _ _)))
    · simpa only [Fintype.card_fin,sectionForm] using Nat.lt_succ_of_le
        (max_le (form_degree _ (fun i=>section4_degree (P i) g)) (nine_degree u g))
  intro y
  rw [←section_read,he,nine_read]

end RKResearch.Certified.Graded.DepthEight.ShortFace
