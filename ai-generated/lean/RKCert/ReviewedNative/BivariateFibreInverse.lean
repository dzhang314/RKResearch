module

public import RKCert.ReviewedNative.IntegerPolyBivariateRootResidue
public import RKCert.ReviewedNative.SDIRK8Split337PolynomialData

@[expose] public section
namespace RKResearch.Certified.Graded.NativePencilProjection
open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open IntegerPolyRootReplay.BivariateResidue
open DepthNine.RegularClock.FrontClock.Split337 DepthNine.RegularClock.KroneckerSource

noncomputable section

/-- Interpret one literal bivariate circuit as a polynomial in the
opening variable, with integer diagonal-polynomial coefficients. -/
def circuitPolynomial (F : Circuit) : TPoly := Kronecker.value (C (X:ZPoly)) X F

theorem circuit_polynomial_map {R : Type*} [CommRing R] (φ : TPoly→+*R) (F : Circuit) :
    φ (circuitPolynomial F)=Kronecker.value (φ (C (X:ZPoly))) (φ X) F :=
  Kronecker.map_value φ _ _ _

theorem pencil_circuit_read {K : Type*} [Field K] (g u : K) (F : Circuit) :
    tEval g u (circuitPolynomial F)=Kronecker.value g u F := by
  rw [circuit_polynomial_map]
  have hg : tEval g u (C (X:ZPoly))=g := by
    change (C (X:ZPoly)).eval₂ (zEval g) u=g
    rw [eval₂_C]
    exact eval₂_X _ _
  have hu : tEval g u X=u := eval₂_X _ _
  rw [hg,hu]

theorem tensorPolynomial_read {K : Type*} [Field K] (g u : K) (f : List ZP) :
    tEval g u (tensorPolynomial f)=tensorRead g u f := by
  let e := tEval g u
  have hu : e X=u := eval₂_X _ _
  have hx : zEval g (X:ZPoly)=g := eval₂_X _ _
  have hg (a : ZP) : e (C (IntegerPolyRootReplay.eval a (X:ZPoly)))=IntegerPolyRootReplay.eval a g := by
    change (C (IntegerPolyRootReplay.eval a (X:ZPoly))).eval₂ (zEval g) u=_
    rw [eval₂_C,Kronecker.map_horner,hx]
  induction f with
  | nil =>
    change e 0=0
    exact map_zero e
  | cons a f ih =>
    change e (C (IntegerPolyRootReplay.eval a (X:ZPoly))+X*tensorPolynomial f)=_
    rw [map_add,map_mul,hu,hg,ih]
    simp only [tensorRead,List.map_cons,horner]

theorem tensorPolynomial_coeff (f : List ZP) (n : ℕ) :
    (tensorPolynomial f).coeff n=IntegerPolyRootReplay.eval (f.getD n []) (X:ZPoly) := by
  induction f generalizing n with
  | nil => simp only [tensorPolynomial,List.map_nil,horner,coeff_zero,List.getD_nil,IntegerPolyRootReplay.eval]
  | cons a f ih =>
    have upd : tensorPolynomial (a::f)=C (IntegerPolyRootReplay.eval a (X:ZPoly))+X*tensorPolynomial f := rfl
    cases n with
    | zero => rw [upd,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,List.getD_cons_zero]
    | succ n =>
      rw [upd,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,List.getD_cons_succ]
      exact ih n

theorem tensorPolynomial_degree (f : List ZP) :
    (tensorPolynomial f).natDegree≤f.length-1 := by
  induction f with
  | nil => simp [tensorPolynomial,horner]
  | cons a f ih =>
    cases f with
    | nil => simp [tensorPolynomial,horner]
    | cons b q =>
      change (C (IntegerPolyRootReplay.eval a (X:ZPoly))+X*tensorPolynomial (b::q)).natDegree≤_
      have t := natDegree_add_le_of_le
        (natDegree_C (IntegerPolyRootReplay.eval a (X:ZPoly))).le
        (natDegree_mul_le_of_le natDegree_X_le ih)
      apply t.trans
      simp only [List.length_cons]
      omega

end

/-- One factor of the diagonal residue. The stored carrier has the
same root relation after multiplying by the stored leading inverse. -/
structure FibreInverseData where
  modulus : ZP
  innerDegree : ℕ
  leadingInverse : ZP
  carrierMonic : Tensor
  inverse : Tensor

local notation "val" => IntegerPolyRootReplay.eval

def FibreInverseData.leadCheck (p : ℤ) (lead : ZP) (d : FibreInverseData) : Bool :=
  SmallResidue.normalize p d.modulus d.innerDegree
    (IntegerPolyRootReplay.mul d.leadingInverse lead)==[1]

def FibreInverseData.carrierCheck (p : ℤ) (coeffs : Tensor) (d : FibreInverseData) : Bool :=
  clean p d.modulus d.innerDegree d.carrierMonic==
    clean p d.modulus d.innerDegree (BivariateResidue.scale d.leadingInverse coeffs)

def FibreInverseData.inverseCheck (p : ℤ) (e : ℕ) (F : Circuit) (d : FibreInverseData) : Bool :=
  compute p d.modulus d.innerDegree d.carrierMonic e
    (.mul (tensorCircuit d.inverse) F)==[[1]]

theorem eval_tensor_eq {R : Type*} [CommRing R] (g u : R) (a : Tensor) :
    evaluate g u a=tensorRead g u a := by
  induction a <;> simp_all only [evaluate,tensorRead,List.map_nil,List.map_cons,horner]

theorem FibreInverseData.leading_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    (p : ℤ) (char : (p:R)=0) (d : FibreInverseData) (lead : ZP)
    (ok : d.leadCheck p lead=true) (g : R) (g0 : val d.modulus g=0) : val lead g≠0 := by
  have eq : SmallResidue.normalize p d.modulus d.innerDegree
      (IntegerPolyRootReplay.mul d.leadingInverse lead)=[1] := beq_iff_eq.mp ok
  have read := SmallResidue.eval_normalize p char g0 d.innerDegree
    (IntegerPolyRootReplay.mul d.leadingInverse lead)
  rw [eq,IntegerPolyRootReplay.eval_mul] at read
  intro zero
  simp only [zero,mul_zero,IntegerPolyRootReplay.eval,Int.cast_one,add_zero,one_ne_zero] at read

theorem FibreInverseData.signal_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    (p : ℤ) (char : (p:R)=0) (d : FibreInverseData) (coeffs : Tensor) (e : ℕ) (F : Circuit)
    (carrierOk : d.carrierCheck p coeffs=true) (inverseOk : d.inverseCheck p e F=true)
    (g u : R) (g0 : val d.modulus g=0) (u0 : tensorRead g u coeffs=0) :
    Kronecker.value g u F≠0 := by
  have eq : clean p d.modulus d.innerDegree d.carrierMonic=
      clean p d.modulus d.innerDegree (BivariateResidue.scale d.leadingInverse coeffs) :=
    beq_iff_eq.mp carrierOk
  have outer := congrArg (evaluate g u) eq
  rw [evaluate_clean p char g0,evaluate_clean p char g0,evaluate_scale,
    eval_tensor_eq g u coeffs,u0,mul_zero] at outer
  have verified : compute p d.modulus d.innerDegree d.carrierMonic e
      (.mul (tensorCircuit d.inverse) F)=[[1]] := beq_iff_eq.mp inverseOk
  have read := BivariateResidue.correct p char g0 outer d.innerDegree e
    (.mul (tensorCircuit d.inverse) F)
  rw [verified] at read
  intro bad
  simp only [Kronecker.value,bad,mul_zero,evaluate,IntegerPolyRootReplay.eval,Int.cast_one,add_zero,one_ne_zero] at read

end RKResearch.Certified.Graded.NativePencilProjection
