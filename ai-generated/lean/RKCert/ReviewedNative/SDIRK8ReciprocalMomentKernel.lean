module

public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! A finite alternating kernel calculation, independent of any tableau,
valuation, or coefficient archive. The kernel vector is never divided
until an individual cofactor is known nonzero. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

structure Vec3 (R : Type*) where
  u : R
  v : R
  w : R

structure FourCols (R : Type*) where
  c0 : Vec3 R
  c1 : Vec3 R
  c2 : Vec3 R
  c3 : Vec3 R

structure FourScalars (R : Type*) where
  k0 : R
  k1 : R
  k2 : R
  k3 : R

variable {R : Type*} [CommRing R]

theorem Vec3.eq_fields {p q : Vec3 R}
    (hu : p.u=q.u) (hv : p.v=q.v) (hw : p.w=q.w) : p=q := by
  cases p
  cases q
  simp_all

def Vec3.add (p q : Vec3 R) : Vec3 R :=
  ⟨p.u+q.u,p.v+q.v,p.w+q.w⟩

def Vec3.scale (z : R) (p : Vec3 R) : Vec3 R :=
  ⟨z*p.u,z*p.v,z*p.w⟩

def Vec3.zero : Vec3 R := ⟨0,0,0⟩

def det3 (a b c : Vec3 R) : R :=
  a.u*(b.v*c.w-b.w*c.v)-a.v*(b.u*c.w-b.w*c.u)+
    a.w*(b.u*c.v-b.v*c.u)

def cofactors (C : FourCols R) : FourScalars R :=
  ⟨det3 C.c1 C.c2 C.c3,-det3 C.c0 C.c2 C.c3,
    det3 C.c0 C.c1 C.c3,-det3 C.c0 C.c1 C.c2⟩

def segre (q : FourScalars R) : R := q.k0*q.k3-q.k1*q.k2

structure Kernel (C : FourCols R) (k : FourScalars R) : Prop where
  u : k.k0*C.c0.u+k.k1*C.c1.u+k.k2*C.c2.u+k.k3*C.c3.u=0
  v : k.k0*C.c0.v+k.k1*C.c1.v+k.k2*C.c2.v+k.k3*C.c3.v=0
  w : k.k0*C.c0.w+k.k1*C.c1.w+k.k2*C.c2.w+k.k3*C.c3.w=0

structure CoRelations (k q : FourScalars R) : Prop where
  e01 : k.k0*q.k1=k.k1*q.k0
  e02 : k.k0*q.k2=k.k2*q.k0
  e03 : k.k0*q.k3=k.k3*q.k0
  e12 : k.k1*q.k2=k.k2*q.k1
  e13 : k.k1*q.k3=k.k3*q.k1
  e23 : k.k2*q.k3=k.k3*q.k2

private theorem det_kernel {C : FourCols R} {k : FourScalars R}
    (h : Kernel C k) (a b : Vec3 R) :
    k.k0*det3 C.c0 a b+k.k1*det3 C.c1 a b+
      k.k2*det3 C.c2 a b+k.k3*det3 C.c3 a b=0 := by
  unfold det3
  linear_combination (a.v*b.w-a.w*b.v)*h.u-
    (a.u*b.w-a.w*b.u)*h.v+(a.u*b.v-a.v*b.u)*h.w

/-- Each deleted-column cofactor is proportional to every kernel
coordinate, with no rank or nonzero-minor hypothesis. -/
theorem cofactor_relations {C : FourCols R} {k : FourScalars R}
    (h : Kernel C k) : CoRelations k (cofactors C) := by
  constructor
  · have e:=det_kernel h C.c2 C.c3
    simp only [cofactors,det3] at e ⊢
    linear_combination -e
  · have e:=det_kernel h C.c1 C.c3
    simp only [cofactors,det3] at e ⊢
    linear_combination e
  · have e:=det_kernel h C.c1 C.c2
    simp only [cofactors,det3] at e ⊢
    linear_combination -e
  · have e:=det_kernel h C.c0 C.c3
    simp only [cofactors,det3] at e ⊢
    linear_combination -e
  · have e:=det_kernel h C.c0 C.c2
    simp only [cofactors,det3] at e ⊢
    linear_combination e
  · have e:=det_kernel h C.c0 C.c1
    simp only [cofactors,det3] at e ⊢
    linear_combination -e

def physicalKernel (x beta lam nu : R) : FourScalars R :=
  ⟨x*lam,beta*lam,x*nu,beta*nu⟩

section Domain
variable [IsDomain R]

/-- The Segre relation transfers through the cofactor proportionalities
even when every cofactor vanishes. A live first or third coordinate is
enough for the specialization used by the reciprocal moment charts. -/
theorem cofactor_segre {C : FourCols R} {k : FourScalars R}
    (h : Kernel C k) (sq : segre k=0) (live : k.k0≠0 ∨ k.k2≠0) :
    segre (cofactors C)=0 := by
  let q:=cofactors C
  have e : CoRelations k q:=cofactor_relations h
  change q.k0*q.k3-q.k1*q.k2=0
  rcases live with nz|nz
  · have z : k.k0^2*(q.k0*q.k3-q.k1*q.k2)=0 := calc
      _=(k.k0*q.k0)*(k.k0*q.k3)-(k.k0*q.k1)*(k.k0*q.k2):=by ring
      _=(k.k0*q.k0)*(k.k3*q.k0)-(k.k1*q.k0)*(k.k2*q.k0):=by
        rw [e.e03,e.e01,e.e02]
      _=segre k*q.k0^2:=by unfold segre;ring
      _=0:=by rw [sq,zero_mul]
    exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ nz)
  · have z : k.k2^2*(q.k0*q.k3-q.k1*q.k2)=0 := calc
      _=(k.k2*q.k0)*(k.k2*q.k3)-(k.k2*q.k1)*(k.k2*q.k2):=by ring
      _=(k.k0*q.k2)*(k.k3*q.k2)-(k.k1*q.k2)*(k.k2*q.k2):=by
        rw [←e.e02,e.e23,←e.e12]
      _=segre k*q.k2^2:=by unfold segre;ring
      _=0:=by rw [sq,zero_mul]
    exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ nz)

theorem physical_segre {C : FourCols R} {x beta lam nu : R}
    (h : Kernel C (physicalKernel x beta lam nu)) (nx : x≠0)
    (live : lam≠0 ∨ nu≠0) : segre (cofactors C)=0 := by
  apply cofactor_segre h
  · unfold segre physicalKernel
    ring
  · rcases live with nl|nn
    · exact Or.inl (mul_ne_zero nx nl)
    · exact Or.inr (mul_ne_zero nx nn)

/-- When the first cofactor is live, derive the exact two cross
equalities for the chart; no fractions occur in this generic layer. -/
theorem physical_ratios_of_first {C : FourCols R} {x beta lam nu : R}
    (h : Kernel C (physicalKernel x beta lam nu)) (nx : x≠0)
    (live : lam≠0 ∨ nu≠0) (nq : (cofactors C).k0≠0) :
    lam≠0 ∧ beta*(cofactors C).k0=x*(cofactors C).k1 ∧
      nu*(cofactors C).k0=lam*(cofactors C).k2 := by
  let q:=cofactors C
  have e : CoRelations (physicalKernel x beta lam nu) q:=cofactor_relations h
  have a : (x*lam)*q.k1=(beta*lam)*q.k0:=e.e01
  have b : (x*lam)*q.k2=(x*nu)*q.k0:=e.e02
  have nl : lam≠0 := by
    intro zl
    have nn : nu≠0:=live.resolve_left (fun bad=>bad zl)
    rw [zl,mul_zero,zero_mul] at b
    exact (mul_ne_zero (mul_ne_zero nx nn) nq) b.symm
  refine ⟨nl,?_,?_⟩
  · apply mul_left_cancel₀ nl
    linear_combination -a
  · apply mul_left_cancel₀ nx
    linear_combination -b

/-- A live second cofactor pays the first cofactor and both needed
cofactor ratios. -/
theorem physical_ratios_of_second {C : FourCols R} {x beta lam nu : R}
    (h : Kernel C (physicalKernel x beta lam nu)) (nx : x≠0)
    (live : lam≠0 ∨ nu≠0) (nq : (cofactors C).k1≠0) :
    (cofactors C).k0≠0 ∧ lam≠0 ∧ beta≠0 ∧
      beta*(cofactors C).k0=x*(cofactors C).k1 ∧
      nu*(cofactors C).k1=lam*(cofactors C).k3 := by
  let q:=cofactors C
  have e : CoRelations (physicalKernel x beta lam nu) q:=cofactor_relations h
  have a : (x*lam)*q.k1=(beta*lam)*q.k0:=e.e01
  have b : (beta*lam)*q.k2=(x*nu)*q.k1:=e.e12
  have c : (beta*lam)*q.k3=(beta*nu)*q.k1:=e.e13
  have nl : lam≠0 := by
    intro zl
    have nn : nu≠0:=live.resolve_left (fun bad=>bad zl)
    rw [zl,mul_zero,zero_mul] at b
    exact (mul_ne_zero (mul_ne_zero nx nn) nq) b.symm
  have nonzero : (beta*lam)*q.k0≠0 := by
    rw [←a]
    exact mul_ne_zero (mul_ne_zero nx nl) nq
  have nq0 : q.k0≠0 := by
    intro z
    exact nonzero (by rw [z,mul_zero])
  have nb : beta≠0 := by
    intro z
    exact nonzero (by rw [z,zero_mul,zero_mul])
  refine ⟨nq0,nl,nb,?_,?_⟩
  · apply mul_left_cancel₀ nl
    linear_combination -a
  · apply mul_left_cancel₀ nb
    linear_combination -c

end Domain
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
