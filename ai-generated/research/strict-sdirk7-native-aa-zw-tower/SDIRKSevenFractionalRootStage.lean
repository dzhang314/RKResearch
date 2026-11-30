module
public import SDIRKSevenFractionalPolynomial
import Mathlib.RingTheory.AlgebraTower

@[expose] public section
namespace RKResearch.FiniteFreeResidueLift

open Polynomial Module
open scoped BigOperators

noncomputable section
set_option linter.style.haveILetI false

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

/-- One normalizable monic extension. Its residue relation is fixed
independently of how exact denominators were cleared. -/
structure FractionalRootStage (ev : A→+*K) (red : A→+*B) (x : K) (n : ℕ) (q : B[X]) where
  integral : A[X]
  degree_le : integral.natDegree≤n
  root : integral.eval₂ ev x=0
  leader_unit : IsUnit (red (integral.coeff n))
  reduced : integral.map red=C (red (integral.coeff n))*q

namespace FractionalRootStage

/-- Input only actual and residue polynomial reads and the checked
residue leading inverse. No actual leading coefficient is posited. -/
def of_coefficients {n : ℕ} (ev : A→+*K) (red : A→+*B) (x : K)
    (a : Fin (n+1)→K) (b : Fin (n+1)→B) (lInv : B)
    (lh : lInv*b (Fin.last n)=1)
    (links : ∀ i,JointFraction ev red (a i) (b i))
    (h : (finitePolynomial a).eval x=0) :
    FractionalRootStage ev red x n (finiteMonic b lInv) := Classical.choice (by
  obtain ⟨p,d,du,deg,evp,rp,lc⟩ := jointFraction_poly ev red a b links
  refine ⟨⟨p,deg,?_,?_,?_⟩⟩
  · rw [evp,h,mul_zero]
  · have u : IsUnit (b (Fin.last n)) :=
      isUnit_iff_exists_inv.mpr ⟨lInv,by rw [mul_comm,lh]⟩
    rw [lc]
    exact du.mul u
  · rw [rp,lc,finiteMonic_scale b lInv lh,←mul_assoc,←map_mul])

variable {ev : A→+*K} {red : A→+*B} {x : K} {n : ℕ} {q : B[X]}

def scaledIntegral (t : FractionalRootStage ev red x n q) : A[X] :=
  scaledMonicRoot t.integral n

abbrev Exact (t : FractionalRootStage ev red x n q) := MonicQuotient.Q t.scaledIntegral
abbrev Residue (q : B[X]) := MonicQuotient.Q q

theorem scaled_integral_root (t : FractionalRootStage ev red x n q) (pos : 0<n) :
    t.scaledIntegral.eval₂ ev (ev (t.integral.coeff n)*x)=0 := by
  rw [scaledIntegral,scaledMonicRoot_eval _ n pos t.degree_le,t.root,mul_zero]

def exactMap (t : FractionalRootStage ev red x n q) (pos : 0<n) : t.Exact→+*K :=
  MonicQuotient.ev _ ev _ (t.scaled_integral_root pos)

def residueMap (t : FractionalRootStage ev red x n q) (pos : 0<n) : t.Exact→+*Residue q :=
  MonicQuotient.ev _ ((algebraMap B (Residue q)).comp red)
    (algebraMap B (Residue q) (red (t.integral.coeff n))*MonicQuotient.root q)
    (scaledRoot_over_residue red _ q n pos t.degree_le t.reduced)

theorem exactMap_scalar (t : FractionalRootStage ev red x n q) (pos : 0<n) (a : A) :
    t.exactMap pos (algebraMap A t.Exact a)=ev a := MonicQuotient.ev_algebraMap _ _ _ _ _

theorem residueMap_scalar (t : FractionalRootStage ev red x n q) (pos : 0<n) (a : A) :
    t.residueMap pos (algebraMap A t.Exact a)=algebraMap B (Residue q) (red a) :=
  MonicQuotient.ev_algebraMap _ _ _ _ _

theorem exactMap_root (t : FractionalRootStage ev red x n q) (pos : 0<n) :
    t.exactMap pos (MonicQuotient.root t.scaledIntegral)=ev (t.integral.coeff n)*x :=
  MonicQuotient.ev_root _ _ _ _

theorem residueMap_root (t : FractionalRootStage ev red x n q) (pos : 0<n) :
    t.residueMap pos (MonicQuotient.root t.scaledIntegral)=
      algebraMap B (Residue q) (red (t.integral.coeff n))*MonicQuotient.root q :=
  MonicQuotient.ev_root _ _ _ _

/-- Existing linked reads survive a new monic stage. -/
theorem old_link (t : FractionalRootStage ev red x n q) (pos : 0<n) {y : K} {b : B}
    (h : JointFraction ev red y b) :
    JointFraction (t.exactMap pos) (t.residueMap pos) y (algebraMap B (Residue q) b) := by
  obtain ⟨p,d,u,e,r⟩ := h
  refine ⟨algebraMap A t.Exact p,algebraMap A t.Exact d,?_,?_,?_⟩
  · rw [t.residueMap_scalar]
    exact u.map _
  · rw [t.exactMap_scalar,t.exactMap_scalar,e]
  · rw [t.residueMap_scalar,t.residueMap_scalar,r,map_mul]

/-- The unscaled actual root is read at its unscaled residue root. The
denominator is the integral leader with certified residue unit. -/
theorem root_link (t : FractionalRootStage ev red x n q) (pos : 0<n) :
    JointFraction (t.exactMap pos) (t.residueMap pos) x (MonicQuotient.root q) := by
  refine ⟨MonicQuotient.root t.scaledIntegral,algebraMap A t.Exact (t.integral.coeff n),?_,?_,?_⟩
  · rw [t.residueMap_scalar]
    exact t.leader_unit.map _
  · rw [t.exactMap_root,t.exactMap_scalar,mul_comm]
  · rw [t.residueMap_root,t.residueMap_scalar,mul_comm]

section Basis
variable [Nontrivial A] [Nontrivial B]

def exactBasis (t : FractionalRootStage ev red x n q) : Basis (Fin n) A t.Exact :=
  MonicQuotient.basis (scaledMonicRoot_monic t.integral n) (scaledMonicRoot_degree t.integral n)

def residueBasis (t : FractionalRootStage ev red x n q) (qm : q.Monic) (qd : q.natDegree=n) :
    Basis (Fin n) B (Residue q) :=
  (MonicQuotient.basis qm qd).isUnitSMul (w:=fun i : Fin n=>(red (t.integral.coeff n))^i.val)
    (fun i=>t.leader_unit.pow i.val)

theorem compatible (t : FractionalRootStage ev red x n q) (pos : 0<n) (qm : q.Monic) (qd : q.natDegree=n) :
    Compatible red (t.residueMap pos) t.exactBasis (t.residueBasis qm qd) :=
  scaledBasis_compatible red t.integral q n pos t.degree_le qm qd t.leader_unit t.reduced

end Basis

end FractionalRootStage

section Compose
variable {R T A₁ B₁ I J : Type*}
  [CommRing R] [CommRing T] [CommRing A₁] [CommRing B₁] [Fintype I] [Fintype J]
  [Algebra R A] [Algebra T B] [Algebra A A₁] [Algebra B B₁]
  [Algebra R A₁] [Algebra T B₁] [IsScalarTower R A A₁] [IsScalarTower T B B₁]

omit [Fintype I] in
/-- Equality of compatible coordinates implies equality of each basis
vector, a useful reusable form for composing variable subextensions. -/
theorem Compatible.basis_vector {ρ : R→+*T} {red : A→+*B}
    {b : Basis I R A} {c : Basis I T B} (h : Compatible ρ red b c) (i : I) :
    red (b i)=c i := by
  classical
  apply c.repr.injective
  ext j
  rw [←h, Basis.repr_self,Basis.repr_self]
  simp only [Finsupp.single_apply]
  split <;> simp

/-- Compatible relative power bases compose to one compatible finite
basis through the two algebra towers. -/
theorem compatible_smulTower (ρ : R→+*T) (red : A→+*B) (red₁ : A₁→+*B₁)
    (b : Basis I R A) (c : Basis I T B) (b₁ : Basis J A A₁) (c₁ : Basis J B B₁)
    (comm : ∀ r,red (algebraMap R A r)=algebraMap T B (ρ r))
    (comm₁ : ∀ a,red₁ (algebraMap A A₁ a)=algebraMap B B₁ (red a))
    (co : Compatible ρ red b c) (co₁ : Compatible red red₁ b₁ c₁) :
    Compatible ρ red₁ (b.smulTower b₁) (c.smulTower c₁) := by
  apply compatible_of_basis_vectors
  · intro r
    rw [IsScalarTower.algebraMap_apply R A A₁,comm₁,comm,IsScalarTower.algebraMap_apply T B B₁]
  · rintro ⟨i,j⟩
    simp only [Basis.smulTower_apply,Algebra.smul_def,map_mul,comm₁,co.basis_vector,co₁.basis_vector]

end Compose

#print axioms FractionalRootStage.of_coefficients
#print axioms FractionalRootStage.root_link
#print axioms FractionalRootStage.compatible
#print axioms compatible_smulTower

end
end RKResearch.FiniteFreeResidueLift
end
