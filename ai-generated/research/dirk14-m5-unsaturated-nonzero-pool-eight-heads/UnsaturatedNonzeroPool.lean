module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.UnsaturatedNonzeroPool

open Lean.Grind

private theorem cancelRightZero {K : Type} [Field K]
    (x y : K) (hy : y ≠ 0) (hxy : x*y=0) : x=0 := by
  have hu : y*y⁻¹=1 := Field.mul_inv_cancel hy
  calc
    x = (x*y)*y⁻¹ := by grind only
    _ = 0 := by rw [hxy]; grind only

/-- The constant parts of the terminal relation and of the paid
    square cannot both hold at a nonzero terminal remainder. -/
theorem constantClash {K : Type} [CommRing K]
    (a v P : K) (h : a*v=1) (hs : v*v=P*v) : a*P=1 := by
  have hv : v=P := by
    calc
      v = a*(v*v) := by grind only
      _ = a*(P*v) := by rw [hs]
      _ = P := by grind only
  rw [← hv]
  exact h

/-- With h a literal mask, overlapping the second core on the
    mask and its complement gives precisely the constant clash. -/
theorem overlapCollapse {K : Type} [CommRing K]
    (a w u ga d n P : K)
    (ht : a*w+d*u=1) (hs : (w+ga*u)*(w+ga*u)=P*w+n*u)
    (hd : d=a*ga) (hn : n=P*ga) :
    a*(w+ga*u)=1 ∧ (w+ga*u)*(w+ga*u)=P*(w+ga*u) := by
  grind only

/-- Exact signed read on the two exceptional amplitude classes.
    The multiplier K is the actual slope of v, not a head grade. -/
theorem signedAffineRead {K : Type} [CommRing K]
    (w0 m kap P q0 q2 R : K)
    (h2 : kap*kap*q2=w0*(P-w0)*q0)
    (hr : R=w0*(w0-P)*q0+m*kap*q2) :
    kap*R=(m-kap)*w0*(P-w0)*q0 := by
  grind only

/-- The actual two support pieces separate the numeric pooled
    Cauchy transform into head and clean residues. -/
theorem residueNumerator {K : Type} [CommRing K]
    (G S P omega H x t : K)
    (h : G+S*P=omega*H) :
    (-S)*(x-t)*P=(x-t)*G-omega*((x-t)*H) := by
  grind only

/-- The first two signed class reads leave the moving reverse
    affine L distinct from the known forward exceptional clock. -/
theorem firstTwoContact {K : Type} [Field K]
    (a b la Va Vb La Lb rA rB C : K) (hC : C ≠ 0)
    (ha : C*La=rA*((la-a)*Va)) (hb : C*Lb=rB*((la-b)*Vb))
    (hr : a^3*(a-2*b)*rB+b^3*(2*a-b)*rA=0) :
    a^3*(a-2*b)*(la-a)*Va*Lb+b^3*(2*a-b)*(la-b)*Vb*La=0 := by
  let U := a^3*(a-2*b)*(la-a)*Va*Lb+b^3*(2*a-b)*(la-b)*Vb*La
  have hU : U*C=0 := by
    dsimp [U]
    calc
      (a^3*(a-2*b)*(la-a)*Va*Lb+b^3*(2*a-b)*(la-b)*Vb*La)*C
          = a^3*(a-2*b)*((la-a)*Va)*(C*Lb)
             +b^3*(2*a-b)*((la-b)*Vb)*(C*La) := by grind only
      _ = (a^3*(a-2*b)*rB+b^3*(2*a-b)*rA)
            *((la-a)*Va)*((la-b)*Vb) := by rw [ha, hb]; grind only
      _ = 0 := by rw [hr]; grind only
  exact cancelRightZero U C hC hU

end RKResearch.DIRK14.M5.UnsaturatedNonzeroPool

#print axioms RKResearch.DIRK14.M5.UnsaturatedNonzeroPool.constantClash
#print axioms RKResearch.DIRK14.M5.UnsaturatedNonzeroPool.overlapCollapse
#print axioms RKResearch.DIRK14.M5.UnsaturatedNonzeroPool.signedAffineRead
#print axioms RKResearch.DIRK14.M5.UnsaturatedNonzeroPool.residueNumerator
#print axioms RKResearch.DIRK14.M5.UnsaturatedNonzeroPool.firstTwoContact
