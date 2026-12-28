module

public import RKCert.ReviewedNative.Chronological.PrimaryCommutator
import Mathlib.Tactic.NoncommRing
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.PrincipalIdealDomain

public section

namespace RKResearch.Certified

/-- A Bézout relation for a power of B and a commuting annihilating
factor constructs the nilpotent primary projection and complementary
inverse. In a matrix algebra the three factors may be chosen as
polynomials in B. -/
theorem primary_split_of_bezout {A : Type*} [Ring A]
    (B F H G : A) (N : ℕ)
    (hBF : Commute B F) (hBH : Commute B H) (hBG : Commute B G)
    (hAnn : B^(N+1)*F=0) (hBez : F*H+B^(N+1)*G=1) :
    let P := F*H
    let R := B^(N+1)*G
    let D := B^N*G
    P*P=P ∧ P+R=1 ∧ Commute B P ∧
      D*B*R=R ∧ R*B*D=R ∧ B^(N+1)*P=0 := by
  dsimp only
  let P := F*H
  let R := B^(N+1)*G
  let D := B^N*G
  change P*P=P ∧ P+R=1 ∧ Commute B P ∧ D*B*R=R ∧ R*B*D=R ∧ B^(N+1)*P=0
  have hP : Commute B P := hBF.mul_right hBH
  have hnil : B^(N+1)*P=0 := by dsimp [P]; rw [←mul_assoc,hAnn,zero_mul]
  have hsum : P+R=1 := hBez
  have hPR : P*R=0 := by
    dsimp [R]
    rw [←mul_assoc,← (hP.pow_left (N+1)).eq,hnil,zero_mul]
  have hPP : P*P=P := by
    calc
      P*P=P*(P+R) := by rw [mul_add,hPR,add_zero]
      _ = P := by rw [hsum,mul_one]
  have hRR : R*R=R := by
    calc
      R*R=(P+R)*R := by rw [add_mul,hPR,zero_add]
      _ = R := by rw [hsum,one_mul]
  have hBD : B*D=R := by dsimp [D,R]; rw [←mul_assoc, ←pow_succ']
  have hDB : D*B=R := by
    dsimp [D,R]
    rw [mul_assoc,←hBG.eq,←mul_assoc,←pow_succ]
  exact ⟨hPP,hsum,hP,by rw [hDB,hRR],by rw [mul_assoc,hBD,hRR],hnil⟩

open Polynomial

/-- Every square matrix over a field has a polynomial primary
projection onto the nilpotent part, a polynomial complementary
projection and a polynomial inverse on the complement. -/
theorem matrix_primary_projection {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (B : Matrix ι ι K) :
    ∃ (N : ℕ) (p u v : K[X]),
      let P := aeval B p
      let R := aeval B u
      let D := aeval B v
      P*P=P ∧ P+R=1 ∧ Commute B P ∧
        D*B*R=R ∧ R*B*D=R ∧ B^N*P=0 := by
  let a := B.charpoly.natTrailingDegree
  have hdiv : (X : K[X])^a ∣ B.charpoly :=
    X_pow_dvd_iff.mpr (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi)
  obtain ⟨g,hfac⟩ := hdiv
  have hg : g.coeff 0 ≠ 0 := by
    have he := coeff_natTrailingDegree_ne_zero.mpr (Matrix.charpoly_monic B).ne_zero
    change B.charpoly.coeff a ≠ 0 at he
    have hcoeff : ((X : K[X])^a*g).coeff a = g.coeff 0 := by
      simpa using coeff_X_pow_mul g a 0
    rwa [hfac,hcoeff] at he
  have hc : IsCoprime (X : K[X]) g :=
    (irreducible_X.isCoprime_or_dvd g).resolve_right (fun h => hg (X_dvd_iff.mp h))
  obtain ⟨u,v,hBez⟩ : IsCoprime ((X : K[X])^(a+1)) g := hc.pow_left
  let F := aeval B g
  let H := aeval B v
  let G := aeval B u
  have hBf (w : K[X]) : Commute B (aeval B w) := by
    simpa only [aeval_X] using (Commute.all (X : K[X]) w).map (aeval B)
  have hAnn0 : B^a*F=0 := by
    have he := Matrix.aeval_self_charpoly B
    rw [hfac,map_mul,map_pow,aeval_X] at he
    exact he
  have hAnn : B^(a+1)*F=0 := by rw [pow_succ',mul_assoc,hAnn0,mul_zero]
  have hb : F*H+B^(a+1)*G=1 := by
    have he := congrArg (aeval B) hBez
    simp only [map_add,map_mul,map_pow,aeval_X,map_one] at he
    dsimp [F,H,G]
    have hu : Commute (aeval B u) (B^(a+1)) := (hBf u).symm.pow_right _
    have hv : Commute (aeval B v) (aeval B g) := (Commute.all v g).map (aeval B)
    rw [hu.eq,hv.eq,add_comm] at he
    exact he
  refine ⟨a+1,g*v,X^(a+1)*u,X^a*u,?_⟩
  simp only [map_mul,map_pow,aeval_X]
  exact primary_split_of_bezout B F H G a (hBf g) (hBf v) (hBf u) hAnn hb

end RKResearch.Certified
