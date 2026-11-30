module

public import SDIRKSevenFiniteFractionBridge
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! # Monic quotient bridge on the small polynomial import closure

The remainder-basis construction is the monic case of Mathlib's
`AdjoinRoot.powerBasisAux'` (Mario Carneiro, Chris Hughes; Apache-2.0).
The broader `AdjoinRoot` import is not needed by this certificate.
-/

namespace RKResearch.FiniteFreeResidueLift.MonicQuotient
open Polynomial Module
open scoped BigOperators

noncomputable section

abbrev Q {R : Type*} [CommRing R] (f : R[X]) := R[X] ⧸ (Ideal.span {f} : Ideal R[X])

variable {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]

def mk (f : R[X]) : R[X] →+* Q f := Ideal.Quotient.mk _

def root (f : R[X]) : Q f := mk f X

theorem mk_eq_mk (f p q : R[X]) : mk f p=mk f q ↔ f ∣ p-q :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

@[simp] theorem mk_self (f : R[X]) : mk f f=0 := by
  change mk f f=mk f 0
  exact (mk_eq_mk _ _ _).mpr (by simp)

@[simp] theorem mk_C (f : R[X]) (x : R) : mk f (C x)=algebraMap R (Q f) x := rfl

def ev (f : R[X]) (ρ : R→+*K) (x : K) (hx : f.eval₂ ρ x=0) : Q f→+*K := by
  refine Ideal.Quotient.lift _ (eval₂RingHom ρ x) ?_
  intro g hg
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hg
  rw [map_mul,coe_eval₂RingHom,hx,zero_mul]

@[simp] theorem ev_mk (f : R[X]) (ρ : R→+*K) (x : K) (hx : f.eval₂ ρ x=0) (p : R[X]) :
    ev f ρ x hx (mk f p)=p.eval₂ ρ x := rfl

@[simp] theorem ev_root (f : R[X]) (ρ : R→+*K) (x : K) (hx : f.eval₂ ρ x=0) :
    ev f ρ x hx (root f)=x := by simp [root]

@[simp] theorem ev_algebraMap (f : R[X]) (ρ : R→+*K) (x : K) (hx : f.eval₂ ρ x=0) (a : R) :
    ev f ρ x hx (algebraMap R (Q f) a)=ρ a := by rw [←mk_C,ev_mk,eval₂_C]

@[simp] theorem eval₂_root (f p : R[X]) :
    p.eval₂ (algebraMap R (Q f)) (root f)=mk f p := by
  have e : algebraMap R (Q f)=(mk f).comp C := by ext a; rfl
  rw [e,show root f=mk f X from rfl,←hom_eval₂,eval₂_C_X]

def red (f : R[X]) (ρ : R→+*S) : Q f→+*Q (f.map ρ) :=
  ev f ((algebraMap S (Q (f.map ρ))).comp ρ) (root (f.map ρ)) (by
    rw [←eval₂_map,eval₂_root,mk_self])

@[simp] theorem red_root (f : R[X]) (ρ : R→+*S) : red f ρ (root f)=root (f.map ρ) := by
  simp [red]

@[simp] theorem red_algebraMap (f : R[X]) (ρ : R→+*S) (x : R) :
    red f ρ (algebraMap R (Q f) x)=algebraMap S (Q (f.map ρ)) (ρ x) := by
  simp [red]

def remLinear {f : R[X]} (hf : f.Monic) : Q f →ₗ[R] R[X] :=
  (Submodule.liftQ _ (Polynomial.modByMonicHom f)
     (fun g (hg : g ∈ (Ideal.span {f}).restrictScalars R) =>
       (mem_ker_modByMonic hf).mpr (Ideal.mem_span_singleton.mp hg))).comp
    (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {f} : Ideal R[X])).symm.toLinearMap

@[simp] theorem remLinear_mk {f : R[X]} (hf : f.Monic) (p : R[X]) :
    remLinear hf (mk f p)=p %ₘ f := rfl

variable [Nontrivial R]

/-- Coordinate projection to the unique remainder of degree less than the monic relation. -/
def basis0 {f : R[X]} (hf : f.Monic) : Basis (Fin f.natDegree) R (Q f) :=
  .ofEquivFun
    { toFun := fun p i => (remLinear hf p).coeff i
      invFun := fun x => mk f <| ∑ i : Fin f.natDegree, monomial i (x i)
      map_add' := fun p q => funext fun i => by simp only [map_add,coeff_add,Pi.add_apply]
      map_smul' := fun r p => funext fun i => by
        simp only [map_smul,AddMonoidAlgebra.coeff_smul_apply,Pi.smul_apply,RingHom.id_apply]
      left_inv := fun p => by
        obtain ⟨q,rfl⟩ := (Ideal.Quotient.mk_surjective (I := Ideal.span {f})) p
        change mk f (∑ i : Fin f.natDegree, monomial i ((remLinear hf (mk f q)).coeff i))=mk f q
        apply (mk_eq_mk _ _ _).mpr
        rw [remLinear_mk,sum_modByMonic_coeff hf degree_le_natDegree,
          modByMonic_eq_sub_mul_div,sub_sub_cancel_left,dvd_neg]
        exact dvd_mul_right _ _
      right_inv := fun x => funext fun i => by
        simp only [remLinear_mk]
        rw [(modByMonic_eq_self_iff hf).mpr,finsetSum_coeff]
        · simp_rw [coeff_monomial,Finsupp.single_apply,Fin.val_eq_val,Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _)]
        · simp_rw [← C_mul_X_pow_eq_monomial]
          exact (degree_eq_natDegree hf.ne_zero).symm ▸ degree_sum_fin_lt _ }

theorem basis0_pow {f : R[X]} (hf : f.Monic) (i : Fin f.natDegree) :
    basis0 hf i=(root f)^i.val := by
  classical
  simp only [basis0,Basis.coe_ofEquivFun,LinearEquiv.coe_symm_mk]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,monomial_one_right_eq_X_pow,map_pow,root]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,monomial_zero_right]
  · simp

def basis {f : R[X]} {d : ℕ} (hf : f.Monic) (hd : f.natDegree=d) : Basis (Fin d) R (Q f) :=
  (basis0 hf).reindex (finCongr hd)

theorem basis_pow {f : R[X]} {d : ℕ} (hf : f.Monic) (hd : f.natDegree=d) (i : Fin d) :
    basis hf hd i=(root f)^i.val := by
  subst d
  simp [basis,basis0_pow]

variable [Nontrivial S]

/-- A polynomial residue unit cannot vanish at any characteristic-zero root.
No reduction map on the target of the exact evaluation is required. -/
theorem detect {f : R[X]} (hf : f.Monic) (ρ : R→+*S) (surj : Function.Surjective ρ)
    (ι : R→+*K) (inj : Function.Injective ι) (x : K) (hx : f.eval₂ ι x=0)
    (a : Q f) (u : IsUnit (red f ρ a)) : ev f ι x hx a≠0 := by
  let b := basis hf rfl
  let c := basis (hf.map ρ) (hf.natDegree_map ρ)
  have compat : Compatible ρ (red f ρ) b c := by
    apply compatible_of_basis_vectors
    · intro r; simp
    · intro j; simp only [b,c,basis_pow,map_pow,red_root]
  exact nonzero_of_residue_unit ρ (red f ρ) ι (ev f ι x hx) b c surj compat
    (ev_algebraMap f ι x hx) inj a u

#print axioms basis_pow
#print axioms detect

end
end RKResearch.FiniteFreeResidueLift.MonicQuotient
end
