module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8QuadraticReverseThreeHeadPencilCore

variable {R : Type u} [Lean.Grind.CommRing R]

theorem cofactorRowLinearization (q k z wx wc sx sc fx fc : R)
    (hx : fx = z*sx) (hc : k*fc = 2*z*sc) :
    q + z^2*(k^2*wx*sx+4*wc*sc) =
      q + z*(k^2*wx*fx+2*k*wc*fc) := by
  calc
    _ = q + z*(k^2*wx*(z*sx)+2*wc*(2*z*sc)) := by grind
    _ = q + z*(k^2*wx*fx+2*wc*(k*fc)) := by rw [hx,hc]
    _ = _ := by grind

theorem derivativeAtPaidPeg (v d f fd s sd l ld rr rd : R)
    (hf : f = d*s) (hr : rr = -(v*d^2*s*l)) :
    v*(2*f*fd*l+f^2*ld)+sd*rr+s*rd =
      s*(v*d^2*(s*ld-sd*l)+2*v*d*fd*l+rd) := by
  rw [hf,hr]
  grind

theorem terminalLinearShape
    (zeroProduct : ∀ a b : R, a*b = 0 → a = 0 ∨ b = 0)
    (k z sx sc fx fc dx dc ax ac : R)
    (hz : z ≠ 0) (hsx : sx ≠ 0) (hsc : sc ≠ 0)
    (hfx : fx = z*sx) (hfc : k*fc = 2*z*sc)
    (hdx : dx = sx*ax) (hdc : dc = sc*ac)
    (ht : k*fx*dc = 2*fc*dx) :
    k^2*ac = 4*ax := by
  have h0 : (z*sx*sc)*(k^2*ac-4*ax) = 0 := by
    calc
      _ = k*k*(z*sx)*(sc*ac)-2*(2*z*sc)*(sx*ax) := by grind
      _ = k*k*fx*dc-2*(k*fc)*dx := by rw [hfx,hfc,hdx,hdc]
      _ = k*(k*fx*dc-2*fc*dx) := by grind
      _ = 0 := by grind
  have h1 : z*sx ≠ 0 := fun h => (zeroProduct z sx h).elim hz hsx
  have h2 : z*sx*sc ≠ 0 := fun h => (zeroProduct _ sc h).elim h1 hsc
  have h3 := (zeroProduct _ _ h0).resolve_left h2
  grind

theorem totalSlopeLoss
    (zeroProduct : ∀ a b : R, a*b = 0 → a = 0 ∨ b = 0)
    (d j rA rT eA eT pad pA pT delta : R)
    (hd : d ≠ 0) (hp : pad ≠ 0) (heA : eA = 0) (heT : eT = 0)
    (hcross : rT*eA-rA*eT = d*j)
    (hA : eA*delta+pad*pA = 0)
    (hT : eT*delta+pad*pT = 0) :
    j = 0 ∧ pA = 0 ∧ pT = 0 := by
  have hj : d*j = 0 := by grind
  have ha : pad*pA = 0 := by grind
  have ht : pad*pT = 0 := by grind
  exact ⟨(zeroProduct _ _ hj).resolve_left hd,
    (zeroProduct _ _ ha).resolve_left hp,(zeroProduct _ _ ht).resolve_left hp⟩

#print axioms cofactorRowLinearization
#print axioms derivativeAtPaidPeg
#print axioms terminalLinearShape
#print axioms totalSlopeLoss
end RKCert.ReviewedNative.SDIRK8QuadraticReverseThreeHeadPencilCore
