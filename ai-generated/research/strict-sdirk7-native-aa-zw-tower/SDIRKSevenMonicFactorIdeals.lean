module
public import SDIRKSevenAAZWResidueModel
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.FiniteFreeResidueLift
open Polynomial

noncomputable section

variable {R T : Type*} [CommRing R] [CommRing T]

/-- A local unit-ideal verification in a surjective quotient only needs
containment of the lost coordinates in the stated factor ideal. -/
theorem ideal_sup_factor_top_of_map (f : R→+*T) (surj : Function.Surjective f)
    (J : Ideal R) (d : R) (ker : RingHom.ker f≤Ideal.span ({d}:Set R))
    (localTop : J.map f=⊤) : J⊔Ideal.span ({d}:Set R)=⊤ := by
  have e : J⊔RingHom.ker f=⊤ := by
    rw [RingHom.ker_eq_comap_bot,←Ideal.comap_map_of_surjective f surj,localTop]
    exact Ideal.comap_top
  exact top_unique (e ▸ sup_le_sup_left ker J)

/-- No explicit CRT inverse is required: if every factor ideal is
unit modulo J and their literal product is zero, J is the unit ideal. -/
theorem ideal_top_of_zero_product
    (J : Ideal R) (ds : List R) (zeroProd : ds.prod=0)
    (each : ∀ d∈ds,J⊔Ideal.span ({d}:Set R)=⊤) : J=⊤ := by
  by_contra nt
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr nt
  let f := Ideal.Quotient.mk J
  have unit (d : R) (mem : d∈ds) : IsUnit (f d) := by
    have j0 : J.map f=⊥ := (Ideal.map_eq_bot_iff_le_ker f).mpr (by rw [Ideal.mk_ker])
    have a := congrArg (Ideal.map f) (each d mem)
    rw [Ideal.map_sup,j0,bot_sup_eq,Ideal.map_top,Ideal.map_span,Set.image_singleton] at a
    exact Ideal.span_singleton_eq_top.mp a
  have all : IsUnit ((ds.map f).prod) := List.prod_isUnit (by
    rintro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact unit y hy)
  have z : (ds.map f).prod=0 := by rw [←map_list_prod,zeroProd,map_zero]
  exact (not_isUnit_zero (M₀:=R⧸J)) (z ▸ all)

namespace MonicQuotient

theorem red_mk (f : R[X]) (ρ : R→+*T) (p : R[X]) :
    red f ρ (mk f p)=mk (f.map ρ) (p.map ρ) := by
  unfold red
  rw [ev_mk,←eval₂_map,eval₂_root]

/-- A factor quotient with target polynomial written in its own
normalized coordinates. -/
def redTo (f : R[X]) (ρ : R→+*T) (g : T[X]) (fg : f.map ρ=g) : Q f→+*Q g := by
  subst g
  exact red f ρ

theorem redTo_root (f : R[X]) (ρ : R→+*T) (g : T[X]) (fg : f.map ρ=g) :
    redTo f ρ g fg (root f)=root g := by subst g; exact red_root f ρ

theorem redTo_alg (f : R[X]) (ρ : R→+*T) (g : T[X]) (fg : f.map ρ=g) (a : R) :
    redTo f ρ g fg (algebraMap R (Q f) a)=algebraMap T (Q g) (ρ a) := by
  subst g
  exact red_algebraMap f ρ a

/-- Normalized monic extension of a quotient: reduction is surjective
because each coefficient of a representative lifts. -/
theorem red_surjective (f : R[X]) (ρ : R→+*T) (surj : Function.Surjective ρ) :
    Function.Surjective (red f ρ) := by
  intro z
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective ρ surj q
  exact ⟨mk f p,red_mk f ρ p⟩

/-- Reduction of a monic quotient loses only the principal factor from
the base. Canonical remainders are essential in this claim. -/
theorem red_ker_le_principal {f : R[X]} (monic : f.Monic) (ρ : R→+*T) (d : R)
    (ker : RingHom.ker ρ≤Ideal.span ({d}:Set R)) :
    RingHom.ker (red f ρ)≤Ideal.span ({algebraMap R (Q f) d}:Set (Q f)) := by
  intro a ha
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change red f ρ (mk f p)=0 at ha
  rw [red_mk] at ha
  have e : (p %ₘ f).map ρ=0 := by
    rw [map_modByMonic ρ monic]
    apply (mem_ker_modByMonic (monic.map ρ)).mpr
    change mk (f.map ρ) (p.map ρ)=mk (f.map ρ) 0 at ha
    simpa only [sub_zero] using (mk_eq_mk _ _ _).mp ha
  have ddiv : C d ∣ p %ₘ f := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have c := congrArg (fun p : T[X]=>p.coeff i) e
    rw [coeff_map,coeff_zero] at c
    exact Ideal.mem_span_singleton.mp (ker c)
  have eq : mk f p=mk f (p%ₘf) := by
    apply (mk_eq_mk _ _ _).mpr
    rw [modByMonic_eq_sub_mul_div,sub_sub_cancel]
    exact dvd_mul_right _ _
  obtain ⟨v,q⟩ := ddiv
  apply Ideal.mem_span_singleton.mpr
  refine ⟨mk f v,?_⟩
  change mk f p=algebraMap R (Q f) d*mk f v
  rw [eq,q,map_mul,mk_C]

theorem redTo_surj (f : R[X]) (ρ : R→+*T) (g : T[X]) (fg : f.map ρ=g)
    (surj : Function.Surjective ρ) : Function.Surjective (redTo f ρ g fg) := by
  subst g
  exact red_surjective f ρ surj

theorem redTo_ker {f : R[X]} (m : f.Monic) (ρ : R→+*T) (g : T[X]) (fg : f.map ρ=g)
    (d : R) (h : RingHom.ker ρ≤Ideal.span ({d}:Set R)) :
    RingHom.ker (redTo f ρ g fg)≤Ideal.span ({algebraMap R (Q f) d}:Set (Q f)) := by
  subst g
  exact red_ker_le_principal m ρ d h

/-- Literal projection to one monic factor of a larger quotient. -/
def toFactor (f q : R[X]) (h : q∣f) : Q f→+*Q q :=
  ev f (algebraMap R (Q q)) (root q) (by
    rw [eval₂_root]
    change mk q f=mk q 0
    apply (mk_eq_mk _ _ _).mpr
    rwa [sub_zero])

theorem toFactor_mk (f q : R[X]) (h : q∣f) (p : R[X]) :
    toFactor f q h (mk f p)=mk q p := by
  rw [toFactor,ev_mk,eval₂_root]

theorem toFactor_surj (f q : R[X]) (h : q∣f) :
    Function.Surjective (toFactor f q h) := by
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨mk f p,toFactor_mk f q h p⟩

theorem toFactor_ker (f q : R[X]) (h : q∣f) :
    RingHom.ker (toFactor f q h)≤Ideal.span ({mk f q}:Set (Q f)) := by
  intro a ha
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change toFactor f q h (mk f p)=mk q 0 at ha
  rw [toFactor_mk] at ha
  have d := (mk_eq_mk _ _ _).mp ha
  rw [sub_zero] at d
  obtain ⟨v,rfl⟩ := d
  apply Ideal.mem_span_singleton.mpr
  exact ⟨mk f v,map_mul _ _ _⟩

/-- Specialization of a monic quotient to one of its known roots. -/
def atRoot (f : R[X]) (a : R) (ha : f.eval a=0) : Q f→+*R :=
  ev f (RingHom.id R) a (by rwa [eval₂_id])

theorem atRoot_surjective (f : R[X]) (a : R) (ha : f.eval a=0) :
    Function.Surjective (atRoot f a ha) := by
  intro b
  exact ⟨algebraMap R (Q f) b,ev_algebraMap _ _ _ _ _⟩

/-- A single checked F/H Bézout identity in E[Z]/F gives the actual
kernel guard for specialization, not just overlap of root projections. -/
theorem atRoot_ker_le_of_bezout (f h : R[X]) (a : R) (ha : f.eval a=0)
    (u : Q f) (bez : u*mk f h=root f-algebraMap R (Q f) a) :
    RingHom.ker (atRoot f a ha)≤Ideal.span ({mk f h}:Set (Q f)) := by
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change (atRoot f a ha) (mk f p)=0 at hx
  rw [atRoot,ev_mk,eval₂_id] at hx
  obtain ⟨v,rfl⟩ := (dvd_iff_isRoot.mpr hx)
  apply Ideal.mem_span_singleton.mpr
  refine ⟨u*mk f v,?_⟩
  change mk f ((X-C a)*v)=mk f h*(u*mk f v)
  rw [map_mul,map_sub,show mk f X=root f from rfl,mk_C,←bez]
  ring

end MonicQuotient

#print axioms ideal_top_of_zero_product
#print axioms MonicQuotient.red_ker_le_principal
#print axioms MonicQuotient.atRoot_ker_le_of_bezout

end
end RKResearch.FiniteFreeResidueLift
end
