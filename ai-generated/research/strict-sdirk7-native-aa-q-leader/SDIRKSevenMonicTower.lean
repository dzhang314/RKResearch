module
public import SDIRKSevenMonicQuotient
public import Mathlib.RingTheory.AlgebraTower

@[expose] public section
namespace RKResearch.FiniteFreeResidueLift.MonicTower

open Polynomial Module
open MonicQuotient (Q mk ev red root basis basis_pow)

noncomputable section
set_option linter.style.haveILetI false

variable {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]
variable (f : R[X]) (g : (Q f)[X]) (ρ : R→+*S)

abbrev Res := Q (f.map ρ)
def upperRed : Q g→+*Q (g.map (red f ρ)) := red g (red f ρ)

variable {f g ρ} [Nontrivial R] [Nontrivial S]

/-- A norm over the product basis detects units in the complete residue tower. -/
theorem detect (hf : f.Monic) (hfpos : 0<f.natDegree) (hg : g.Monic) (surj : Function.Surjective ρ)
    (ι : R→+*K) (inj : Function.Injective ι) (x : K) (hx : f.eval₂ ι x=0)
    (y : K) (hy : g.eval₂ (ev f ι x hx) y=0)
    (a : Q g) (u : IsUnit (upperRed f g ρ a)) : ev g (ev f ι x hx) y hy a≠0 := by
  haveI : Nonempty (Fin f.natDegree) := Fin.pos_iff_nonempty.mp hfpos
  haveI : Nontrivial (Q f) := (basis hf rfl).equivFun.symm.injective.nontrivial
  haveI : Nontrivial (Q (f.map ρ)) :=
    (basis (hf.map ρ) (hf.natDegree_map ρ)).equivFun.symm.injective.nontrivial
  let b := (basis hf rfl).smulTower (basis hg rfl)
  let c := (basis (hf.map ρ) (hf.natDegree_map ρ)).smulTower
    (basis (hg.map (red f ρ)) (hg.natDegree_map (red f ρ)))
  have compat : Compatible ρ (upperRed f g ρ) b c := by
    apply compatible_of_basis_vectors
    · intro r
      change upperRed f g ρ (algebraMap (Q f) (Q g) (algebraMap R (Q f) r)) =
        algebraMap (Q (f.map ρ)) (Q (g.map (red f ρ))) (algebraMap S (Q (f.map ρ)) (ρ r))
      simp only [upperRed,MonicQuotient.red_algebraMap]
    · rintro ⟨i,j⟩
      simp only [b,c,Basis.smulTower_apply,basis_pow,upperRed]
      rw [Algebra.smul_def (R:=Q f) (A:=Q g) ((root f)^i.val) ((root g)^j.val),
        Algebra.smul_def (R:=Q (f.map ρ)) (A:=Q (g.map (red f ρ)))
          ((root (f.map ρ))^i.val) ((root (g.map (red f ρ)))^j.val)]
      simp only [map_mul,map_pow,MonicQuotient.red_algebraMap,MonicQuotient.red_root]
  apply nonzero_of_residue_unit ρ (upperRed f g ρ) ι (ev g (ev f ι x hx) y hy)
    b c surj compat _ inj a u
  intro r
  change ev g (ev f ι x hx) y hy (algebraMap (Q f) (Q g) (algebraMap R (Q f) r))=ι r
  simp only [MonicQuotient.ev_algebraMap]

#print axioms detect

end
end RKResearch.FiniteFreeResidueLift.MonicTower
end
