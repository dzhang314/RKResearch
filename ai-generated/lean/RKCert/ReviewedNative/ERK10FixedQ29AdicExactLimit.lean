module

public import RKCert.ReviewedNative.ERK10FixedQ29AdicAdjointHigh
public import RKCert.ReviewedNative.ERK10FixedQ29AdicNonlinearLimit
public import RKCert.BaseChange

@[expose] public section
namespace RKResearch.Certified.ERK10FixedQ29Adic.Physical
open Nonlinear Digits Polynomial
open scoped BigOperators Ring
noncomputable section
set_option maxHeartbeats 570000
variable {R S : Type*} [CommRing R] [CommRing S]

def order10UnitDefect (A : Matrix (Fin 15) (Fin 15) R) (w : Fin 15→R) : R :=
  ((physicalBush 10).density:R)*RKCert.weight A w (physicalBush 10)-1

def Exact15Order10 (A : Matrix (Fin 15) (Fin 15) R) (w : Fin 15→R) : Prop :=
  RKResearch.ERK A ∧ RKResearch.HasOrder 10 A w ∧ ¬ RKResearch.HasOrder 11 A w ∧
    IsUnit (order10UnitDefect A w)

theorem exact15_order10_intro [Nontrivial R] {A : Matrix (Fin 15) (Fin 15) R} {w : Fin 15→R}
    (hA : RKResearch.ERK A) (hO : RKResearch.HasOrder 10 A w)
    (hU : IsUnit (order10UnitDefect A w)) : Exact15Order10 A w := by
  refine ⟨hA,hO,?_,hU⟩
  intro h
  apply hU.ne_zero
  exact sub_eq_zero.mpr
    ((RKCert.ReviewedOrderBridge.hasOrder_iff _ _ _).1 h (physicalBush 10) (by decide +kernel))

theorem Exact15Order10.map [Nontrivial S] {A : Matrix (Fin 15) (Fin 15) R} {w : Fin 15→R}
    (h : Exact15Order10 A w) (f : R→+*S) :
    Exact15Order10 (A.map f) (fun i=>f (w i)) := by
  have hE : RKResearch.ERK (A.map f) := by
    intro i j hij
    change f (A i j)=0
    rw [h.1 hij,map_zero]
  have hD : f (order10UnitDefect A w)=order10UnitDefect (A.map f) (fun i=>f (w i)) := by
    simp only [order10UnitDefect,map_sub,map_mul,map_natCast,map_one]
    exact congrArg (fun z=>((physicalBush 10).density:S)*z-1)
      (RKCert.map_weight f A w (physicalBush 10))
  exact exact15_order10_intro hE (h.2.1.map f) (hD ▸ h.2.2.2.map f)

section Actual
variable (ρ : R→+*F) [IsLocalHom ρ]

/-- The same true physical construction works over any local chart with
an appropriate simple-root lifting principle. -/
theorem exists_exact15_order10_of_simpleLift (hlift : SimpleLift ρ) :
    ∃ (A : Matrix (Fin 15) (Fin 15) R) (w : Fin 15→R), Exact15Order10 A w := by
  obtain ⟨c,a,b,hp,hc,hRoot,ha,_,hb,hOther,_⟩ := scalar_existence ρ hlift
  have h := actual_exact10 ρ c a b hp hc ha hb hRoot hOther
  exact ⟨_,_,h.1,h.2.1,h.2.2,actual_exact10_unit_bush ρ c a b hp hc ha hb hRoot hOther⟩

end Actual

/-- Native exact width fifteen over the compatible 29-adic integer ring;
the tableau and the unit order-eleven discrepancy are the actual fixed-q
construction, not pointwise independently guessed tableaux. -/
theorem exists_fixedQ29Adic_exact15_order10 :
    ∃ (A : Matrix (Fin 15) (Fin 15) Z29Limit) (w : Fin 15→Z29Limit), Exact15Order10 A w := by
  obtain ⟨c,a,b,hp,hc,_,hRoot,ha,_,hb,hOther,_⟩ := exact_nonlinear_limit
  have h := actual_exact10 reduce c a b hp hc ha hb hRoot hOther
  exact ⟨_,_,h.1,h.2.1,h.2.2,actual_exact10_unit_bush reduce c a b hp hc ha hb hRoot hOther⟩

/-- A single compatible Lean witness gives exact order ten simultaneously
at every positive power of 29. Compatibility is by the defining
project-down equation of its coefficients. -/
theorem exists_fixedQ29Adic_compatible15_order10 :
    ∃ (A : Matrix (Fin 15) (Fin 15) Z29Limit) (w : Fin 15→Z29Limit),
      Exact15Order10 A w ∧
      (∀ n, Exact15Order10 (A.map (project n)) (fun i=>project n (w i))) ∧
      (∀ n i j, down n (project (n+1) (A i j))=project n (A i j)) ∧
      (∀ n i, down n (project (n+1) (w i))=project n (w i)) := by
  obtain ⟨A,w,h⟩ := exists_fixedQ29Adic_exact15_order10
  refine ⟨A,w,h,?_,fun n i j=>project_down n (A i j),fun n i=>project_down n (w i)⟩
  intro n
  letI : Nontrivial (Level n) := (res n).domain_nontrivial
  exact h.map (project n)

theorem exists_fixedQ29Power_exact15_order10 (n : ℕ) :
    ∃ (A : Matrix (Fin 15) (Fin 15) (Level n)) (w : Fin 15→Level n), Exact15Order10 A w := by
  obtain ⟨A,w,_,h,_⟩ := exists_fixedQ29Adic_compatible15_order10
  exact ⟨_,_,h n⟩

/-- The same width-fifteen result in any nontrivial commutative ring of
characteristic exactly 29^(n+1), with an explicit surviving unit defect. -/
theorem exists_exact15_order10_char29Pow (n : ℕ) [Nontrivial R] [CharP R (modulus n)] :
    ∃ (A : Matrix (Fin 15) (Fin 15) R) (w : Fin 15→R), Exact15Order10 A w := by
  obtain ⟨A,w,h⟩ := exists_fixedQ29Power_exact15_order10 n
  let f : Level n→+*R := ZMod.castHom (dvd_refl (modulus n)) R
  exact ⟨_,_,h.map f⟩

end
end RKResearch.Certified.ERK10FixedQ29Adic.Physical

#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.exists_exact15_order10_of_simpleLift
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.exists_fixedQ29Adic_exact15_order10
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.exists_fixedQ29Adic_compatible15_order10
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.exists_fixedQ29Power_exact15_order10
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.exists_exact15_order10_char29Pow
