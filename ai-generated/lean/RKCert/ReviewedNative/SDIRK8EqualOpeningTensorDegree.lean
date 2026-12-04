module

public import RKCert.ReviewedNative.SDIRK8ClockFirstRatioTensorDegree
public import RKCert.ReviewedNative.SDIRK8FrontNormSpecialization

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
open Polynomial IntegerPolyRootReplay KroneckerSource SymmetricSource
variable {R : Type*} [CommRing R]

theorem map_nested {S : Type*} [CommRing S] (φ : R→+*S) (z : R) (c : List R) :
    φ (horner z c)=horner (φ z) (c.map φ) := by
  induction c with
  | nil=>exact map_zero φ
  | cons a c ih=>simp only [horner,map_add,map_mul,List.map_cons,ih]

theorem map_tensor {S : Type*} [CommRing S] (φ : R→+*S) (g a b : R) (p : List (List ZP)) :
    φ (tensorValue g a b p)=tensorValue (φ g) (φ a) (φ b) p := by
  simp only [tensorValue,map_nested,List.map_map,Function.comp_def,Kronecker.map_horner φ]

theorem nested_degree (a : R[X]) (ha : a.natDegree≤2) (t : List R) :
    (horner a (t.map C)).natDegree≤2*(t.length-1) := by
  induction t with
  | nil=>simp [horner]
  | cons x t ih=>
    cases t with
    | nil=>simp [horner]
    | cons y q=>
      have h:=natDegree_add_le_of_le (natDegree_C x).le (natDegree_mul_le_of_le ha ih)
      apply h.trans
      simp only [List.length_cons]
      omega

/-- Restriction to the equal-opening diagonal sends both symmetric variables
to polynomials of degree at most two. Triangle degree counts both, even when
some leading terms vanish. -/
theorem tensor_degree (g : R) (a b : R[X]) (ha : a.natDegree≤2) (hb : b.natDegree≤2)
    (t : List (List ZP)) : (tensorValue (C g) a b t).natDegree≤2*triangleDegree t := by
  have column (p : List ZP) : (horner a (p.map (fun f=>IntegerPolyRootReplay.eval f (C g)))).natDegree≤2*(p.length-1) :=by
    simpa only [List.map_map,Function.comp_def,Kronecker.map_horner,List.length_map] using
      nested_degree a ha (p.map (fun f=>IntegerPolyRootReplay.eval f g))
  induction t with
  | nil=>simp [tensorValue,horner,triangleDegree]
  | cons p t ih=>
    cases t with
    | nil=>simpa only [tensorValue,List.map_cons,List.map_nil,horner,mul_zero,add_zero,triangleDegree] using column p
    | cons q r=>
      have h:=natDegree_add_le_of_le (column p) (natDegree_mul_le_of_le hb ih)
      apply h.trans
      simp only [triangleDegree]
      omega

noncomputable def clockPoly (g : R) : R[X] := tensorValue (C g) (X+X) (X*X) coefficients

theorem clock_degree (g : R) : (clockPoly g).natDegree≤36 := by
  have x : (X:R[X]).natDegree≤1:=natDegree_X_le
  have plus : ((X:R[X])+X).natDegree≤2:=(natDegree_add_le_of_le x x).trans (by decide)
  have times : ((X:R[X])*X).natDegree≤2:=natDegree_mul_le_of_le x x
  have n:=tensor_degree g (X+X) (X*X) plus times coefficients
  rwa [coefficients_triangle] at n

theorem clock_map {S : Type*} [CommRing S] (φ : R→+*S) (g : R) :
    (clockPoly g).map φ=clockPoly (φ g) := by
  simp only [clockPoly,←Polynomial.coe_mapRingHom φ,map_tensor]
  simp only [Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_X,Polynomial.map_mul,Polynomial.map_add]

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
