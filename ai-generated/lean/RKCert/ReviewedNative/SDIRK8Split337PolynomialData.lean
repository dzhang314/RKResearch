module

public import RKCert.ReviewedNative.SDIRK8Split337SaturationData
public import RKCert.ReviewedNative.SDIRK8EqualOpeningPolynomials

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

open Polynomial IntegerPolyRootReplay RKResearch.Certified.Graded.NativePencilProjection
open IntegerPolyRootReplay.Kronecker KroneckerSource

noncomputable def diagonalPoly (i : Fin 6) : ZPoly :=
  IntegerPolyRootReplay.eval (diagonalData i) (X:ZPoly)

noncomputable def tensorPolynomial (p : List ZP) : TPoly :=
  horner X (p.map (fun c=>C (IntegerPolyRootReplay.eval c (X:ZPoly))))

noncomputable def openingPoly (i : Fin 6) : TPoly :=
  tensorPolynomial (openingData i)

theorem polynomial_map {R : Type*} [CommRing R] (e : ZPoly→+*R) (p : List ZP) :
    (tensorPolynomial p).map e=
      horner X (p.map (fun a=>C (IntegerPolyRootReplay.eval a (e X)))) := by
  let φ : ZPoly[X]→+*R[X] := Polynomial.mapRingHom e
  have hx : φ X=X := Polynomial.map_X e
  have hc (a : ZP) : φ (C (IntegerPolyRootReplay.eval a (X:ZPoly)))=
      C (IntegerPolyRootReplay.eval a (e X)) := by
    change (C (IntegerPolyRootReplay.eval a (X:ZPoly))).map e=_
    rw [Polynomial.map_C,Kronecker.map_horner]
  change φ (horner X (p.map (fun a=>C (IntegerPolyRootReplay.eval a (X:ZPoly)))))=_
  rw [map_nested,hx]
  simp only [List.map_map,Function.comp_def,hc]

theorem diagonalPoly_read {K : Type*} [Field K] (i : Fin 6) (g : K) :
    zEval g (diagonalPoly i)=diagonalRoot i g := by
  change zEval g (IntegerPolyRootReplay.eval (diagonalData i) (X:ZPoly))=
    IntegerPolyRootReplay.eval (diagonalData i) g
  have x : zEval g (X:ZPoly)=g := Polynomial.eval₂_X _ _
  rw [Kronecker.map_horner,x]

theorem openingPoly_read {K : Type*} [Field K] (i : Fin 6) (g u : K) :
    tEval g u (openingPoly i)=opening i g u := by
  change (tensorPolynomial (openingData i)).eval₂ (zEval g) u=_
  have x : zEval g (X:ZPoly)=g := Polynomial.eval₂_X _ _
  rw [←Polynomial.eval_map,polynomial_map,x]
  let e := Polynomial.evalRingHom u
  change e (horner X ((openingData i).map (fun a=>C (IntegerPolyRootReplay.eval a g))))=_
  rw [map_nested]
  simp only [e,Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C,
    List.map_map,Function.comp_def,opening,tensorRead]

theorem openingNorm_read {K : Type*} [Field K] (g u : K) :
    tEval g u (normPoly (X:ZPoly))=Legendre.FullFourth.norm g u u := by
  change (normPoly (X:ZPoly)).eval₂ (zEval g) u=_
  have x : zEval g (X:ZPoly)=g := Polynomial.eval₂_X _ _
  rw [←Polynomial.eval_map,normPoly_map,x,normPoly_eval]

private theorem tensorDegreeOne {R : Type*} [CommRing R] (p : List R) :
    (horner (X:R[X]) (p.map C)).natDegree≤p.length-1 := by
  induction p with
  | nil=>simp [horner]
  | cons a p ih=>
    cases p with
    | nil=>simp [horner]
    | cons b q=>
      have h:=natDegree_add_le_of_le (natDegree_C a).le (natDegree_mul_le_of_le natDegree_X_le ih)
      apply h.trans
      simp only [List.length_cons]
      omega

theorem openingPoly_degree (i : Fin 6) :
    (openingPoly i).natDegree≤(openingData i).length-1 := by
  unfold openingPoly tensorPolynomial
  simpa only [List.map_map,Function.comp_def,List.length_map] using
    tensorDegreeOne ((openingData i).map (fun c=>IntegerPolyRootReplay.eval c (X:ZPoly)))

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337
