module

/-! Cleared exceptional-slope scalar identities for the live-G fourth. -/@[expose] public section
namespace RKResearch.DIRK11LiveGMinusOne
open Lean.Grind
variable {R : Type} [CommRing R]

/-- At slope minus one the true Volterra identity cancels N²V exactly.
No inverse of the lost slope factor is involved. -/
theorem exact_minus_volterra (x beta ell n nv nxv n2v nbv : R)
    (comm : nxv=x*nv-n2v)
    (affine : nbv=beta*nv-nxv)
    (driver : n2v=nbv-ell*n) :
    ell*n=(beta-x)*nv := by
  calc
    ell*n=nbv-n2v := by rw [driver]; grind
    _=(beta-x)*nv := by rw [affine,comm]; grind

/-- The first new ghost's diagonal is controlled by the *fourth*
B(1), not the lost factor 1+slope or the ghost B-value. -/
theorem first_ghost_minus (r B₁ Br Cr d : R)
    (clock : Br+r-1=B₁)
    (h₁ : Cr=d*Br)
    (h₂ : Cr=(r-1)*(Br-d)) :
    B₁*d=(r-1)*Br ∧ B₁*Cr=(r-1)*Br^2 := by
  have hd : B₁*d=(r-1)*Br := calc
    B₁*d=(Br+r-1)*d := by rw [clock]
    _=d*Br+(r-1)*d := by grind
    _=(r-1)*Br := by rw [←h₁,h₂]; grind
  refine ⟨hd, ?_⟩
  calc
    B₁*Cr=(B₁*d)*Br := by rw [h₁]; grind
    _=_ := by rw [hd]; grind

/-- The square residual uses the original unscaled coefficient relation. -/
theorem square_gate (L K B C : R)
    (h : L*K=B^2-(1+(-1:R))*C) :
    L*K=B^2 := by rw [h]; grind

end RKResearch.DIRK11LiveGMinusOne
#print axioms RKResearch.DIRK11LiveGMinusOne.exact_minus_volterra
#print axioms RKResearch.DIRK11LiveGMinusOne.first_ghost_minus
#print axioms RKResearch.DIRK11LiveGMinusOne.square_gate
