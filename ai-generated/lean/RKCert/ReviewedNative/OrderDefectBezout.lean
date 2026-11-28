module

public import RKResearch.OrderConditions

@[expose] public section

namespace RKResearch
open scoped Matrix

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]

/-- The normalized rooted order equation, written with zero right-hand side. -/
def orderDefect (A : Matrix ι ι R) (b : ι → R) (t : FiniteRootedTree) : R :=
  (t.factorial : R) * (b ⬝ᵥ Φ t A) - 1

theorem orderDefect_map (f : R →+* S) (A : Matrix ι ι R) (b : ι → R)
    (t : FiniteRootedTree) :
    f (orderDefect A b t) = orderDefect (A.map f) (f ∘ b) t := by
  simp only [orderDefect, map_sub, map_one, map_mul, map_natCast,
    RingHom.map_dotProduct, map_Φ]

/-- Two rooted defects that generate the unit ideal obstruct the same order
after every unital change of coefficients to a nonzero ring. -/
theorem not_hasOrder_map_of_defect_bezout [Nontrivial S] {p : Nat}
    {A : Matrix ι ι R} {b : ι → R} {t u : FiniteRootedTree}
    (ht : t.order ≤ p) (hu : u.order ≤ p) {x y : R}
    (h : x * orderDefect A b t + y * orderDefect A b u = 1) (f : R →+* S) :
    ¬ HasOrder p (A.map f) (f ∘ b) := by
  intro hOrder
  have hm := congrArg f h
  rw [map_add, map_mul, map_mul, orderDefect_map, orderDefect_map, map_one] at hm
  have hdt : orderDefect (A.map f) (f ∘ b) t = 0 := by
    rw [orderDefect, hOrder t ht, sub_self]
  have hdu : orderDefect (A.map f) (f ∘ b) u = 0 := by
    rw [orderDefect, hOrder u hu, sub_self]
  exact zero_ne_one (by simpa only [hdt, hdu, mul_zero, add_zero] using hm)

theorem exact_order_map_of_defect_bezout [Nontrivial S] {p : Nat}
    {A : Matrix ι ι R} {b : ι → R} (hOrder : HasOrder p A b)
    {t u : FiniteRootedTree} (ht : t.order ≤ p + 1) (hu : u.order ≤ p + 1)
    {x y : R} (h : x * orderDefect A b t + y * orderDefect A b u = 1)
    (f : R →+* S) :
    HasOrder p (A.map f) (f ∘ b) ∧ ¬ HasOrder (p + 1) (A.map f) (f ∘ b) :=
  ⟨hOrder.map f, not_hasOrder_map_of_defect_bezout ht hu h f⟩

end RKResearch

#print axioms RKResearch.exact_order_map_of_defect_bezout
