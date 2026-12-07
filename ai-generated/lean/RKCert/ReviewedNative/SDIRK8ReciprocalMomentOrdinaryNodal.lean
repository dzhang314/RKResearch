module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHeadAlgebra
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentNaturality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The ordinary reciprocal nodal words have identical mark scale x.
They are evaluated after removing the one known common x factor,
so their field values will be x² times the old archive reads. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R S : Type*} [CommRing R] [CommRing S]

def ordinaryMarkFlow (x : R) : List R→(ℕ→R)→ℕ→R
  | [],h,j=>h j
  | a::as,h,j=>(j+1:ℕ)*x*ordinaryMarkFlow x as h (j+1)-
      a*ordinaryMarkFlow x as h j

def ordinaryHop (x : R) (h : ℕ→R) (j : ℕ) := x*h (j+1)-h j

def ordinaryDividedE (x v a5 : R) (as : List R) : R :=
  ordinaryMarkFlow x (a5::as) (signedHead x v).eval 0

def ordinaryDividedO (x v a a5 : R) (as : List R) : R :=
  (a-a5)*ordinaryMarkFlow x as (ordinaryHop x (signedHead x v).eval) 0

theorem ordinaryMarkFlow_map (f : R→+*S) (x : R) (as : List R) (h : ℕ→R) (j : ℕ) :
    f (ordinaryMarkFlow x as h j)=
      ordinaryMarkFlow (f x) (as.map f) (fun i=>f (h i)) j := by
  induction as generalizing j with
  | nil=>rfl
  | cons a as ih=>
    simp only [ordinaryMarkFlow,List.map_cons,map_sub,map_mul,map_natCast,ih]

theorem ordinaryMarkFlow_zero (as : List R) (h : ℕ→R) (j : ℕ) :
    ordinaryMarkFlow 0 as h j=(as.map fun a=> -a).prod*h j := by
  induction as generalizing j with
  | nil=>simp [ordinaryMarkFlow]
  | cons a as ih=>
    simp only [ordinaryMarkFlow,List.map_cons,List.prod_cons,ih]
    ring

theorem signedHead_map (f : R→+*S) (x v : R) :
    (signedHead x v).map f=signedHead (f x) (f v) := by
  apply Head4.eq_fields
  all_goals simp [signedHead,Head4.map,map_ofNat]

theorem ordinaryDividedE_map (f : R→+*S) (x v a5 : R) (as : List R) :
    f (ordinaryDividedE x v a5 as)=ordinaryDividedE (f x) (f v) (f a5) (as.map f) := by
  simp only [ordinaryDividedE,ordinaryMarkFlow_map,List.map_cons,Head4.map_eval,signedHead_map]

theorem ordinaryDividedO_map (f : R→+*S) (x v a a5 : R) (as : List R) :
    f (ordinaryDividedO x v a a5 as)=ordinaryDividedO (f x) (f v) (f a) (f a5) (as.map f) := by
  simp only [ordinaryDividedO,map_sub,map_mul,ordinaryMarkFlow_map,ordinaryHop,
    Head4.map_eval,signedHead_map]
  rfl

def ordinaryLeadingScale (v : R) (as : List R) :=
  -(as.map fun a=> -a).prod*(signedHead (0:R) v).eval 0

theorem ordinary_divided_at_zero (v a a5 : R) (as : List R) :
    ordinaryDividedE 0 v a5 as=ordinaryLeadingScale v as*a5 ∧
      ordinaryDividedO 0 v a a5 as=ordinaryLeadingScale v as*(a-a5) := by
  constructor
  · simp only [ordinaryDividedE,ordinaryMarkFlow_zero,List.map_cons,List.prod_cons,ordinaryLeadingScale]
    ring
  · simp only [ordinaryDividedO,ordinaryMarkFlow_zero,ordinaryHop,ordinaryLeadingScale]
    ring

theorem signedHead_zero_mass (v : R) :
    (signedHead (0:R) v).eval 0=40320*(2*v^2*(v-1)) := by
  norm_num [signedHead,Head4.eval,massMoment]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
