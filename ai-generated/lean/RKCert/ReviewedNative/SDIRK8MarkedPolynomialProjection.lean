module

public import RKCert.ReviewedNative.GradedBivariatePolynomialBox
public import RKCert.ReviewedNative.GradedPaddedProjection
public import RKCert.ReviewedNative.SDIRK8OriginalThreeMarkedGates

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open Polynomial MarkedCell CenteredRead PaddedProjection
variable {R S K : Type*} [CommRing R] [CommRing S]

theorem map_marked (f : R→+*S) (j : Placement) (g x y : R) :
    f (marked j g x y)=marked j (f g) (f x) (f y) := by
  cases j <;> simp only [marked,gateWith,clearGate,map_add,map_sub,map_pow,map_mul,map_value]

noncomputable def first (g x : R) : R[X] := value dataNNN (C g) (C x) X
noncomputable def other (j : Placement) (g x : R) : R[X] := marked j (C g) (C x) X

theorem first_map (f : R→+*S) (g x : R) :
    (first g x).map f=first (f g) (f x) := by
  simpa only [first,Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_X] using
    map_value (Polynomial.mapRingHom f) dataNNN (C g) (C x) X

theorem other_map (f : R→+*S) (j : Placement) (g x : R) :
    (other j g x).map f=other j (f g) (f x) := by
  simpa only [other,Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_X] using
    map_marked (Polynomial.mapRingHom f) j (C g) (C x) X

theorem first_read (g x y : R) : (first g x).eval y=value dataNNN g x y := by
  simpa only [first,coe_evalRingHom,eval_C,eval_X] using map_value (evalRingHom y) dataNNN (C g) (C x) X

theorem other_read (j : Placement) (g x y : R) : (other j g x).eval y=marked j g x y := by
  simpa only [other,coe_evalRingHom,eval_C,eval_X] using map_marked (evalRingHom y) j (C g) (C x) X

variable [Field K]

theorem other_box (j : Placement) (g : K) : Box (other j (C g) (X:K[X])) 9 9 := by
  have ver (a b c d e f h : Cell) :
      Box (clearGate (value a (C (C g)) (C (X:K[X])) (X:(K[X])[X]))
        (value b (C (C g)) (C (X:K[X])) X) (value c (C (C g)) (C (X:K[X])) X)
        (value d (C (C g)) (C (X:K[X])) X) (value e (C (C g)) (C (X:K[X])) X)
        (value f (C (C g)) (C (X:K[X])) X) (value h (C (C g)) (C (X:K[X])) X)) 9 9 := by
    unfold clearGate
    rw [pow_two]
    exact (((value_box a g).times (value_box a g)).times (value_box d g)).minus
      ((value_box a g).times (((value_box b g).times (value_box e g)).plus ((value_box c g).times (value_box f g)))) |>.plus
      (((value_box b g).times (value_box c g)).times (value_box h g))
  cases j <;> exact ver _ _ _ _ _ _ _

noncomputable def projection (j : Placement) (g : K) :=
  (first (C g) (X:K[X])).resultant (other j (C g) (X:K[X])) 3 9

theorem projection_degree (j : Placement) (g : K) : (projection j g).natDegree≤54 :=
  degree_projection 3 9 3 9 (value_box dataNNN g).inner (other_box j g).inner

theorem specialize (j : Placement) (g x : K) :
    (projection j g).eval x=(first g x).resultant (other j g x) 3 9 := by
  have a : (first (C g) (X:K[X])).map (evalRingHom x)=first g x:=by
    rw [first_map]
    change first ((C g).eval x) ((X:K[X]).eval x)=_
    rw [Polynomial.eval_C,Polynomial.eval_X]
  have b : (other j (C g) (X:K[X])).map (evalRingHom x)=other j g x:=by
    rw [other_map]
    change other j ((C g).eval x) ((X:K[X]).eval x)=_
    rw [Polynomial.eval_C,Polynomial.eval_X]
  exact (resultant_map_map (first (C g) (X:K[X])) (other j (C g) X) 3 9 (evalRingHom x)).symm.trans
    (congrArg₂ (fun f h : K[X]=>resultant f h 3 9) a b)

theorem cut_degrees (j : Placement) (g x : K) :
    (first g x).natDegree≤3 ∧ (other j g x).natDegree≤9 := by
  have z:=(value_box dataNNN g).outer
  change (first (C g) (X:K[X])).natDegree≤3 at z
  have a:=((natDegree_map_le (f:=evalRingHom x) (p:=first (C g) X)).trans z)
  have b:=((natDegree_map_le (f:=evalRingHom x) (p:=other j (C g) X)).trans (other_box j g).outer)
  simpa only [first_map,other_map,coe_evalRingHom,eval_X,eval_C] using And.intro a b

theorem zero_at_original {j : Placement} {g x y : K} (c : value dataNNN g x y=0)
    (d : marked j g x y=0) : (projection j g).eval x=0 := by
  rw [specialize]
  exact common_root (cut_degrees j g x).1 (cut_degrees j g x).2 (by decide)
    ((first_read g x y).trans c) ((other_read j g x y).trans d)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
