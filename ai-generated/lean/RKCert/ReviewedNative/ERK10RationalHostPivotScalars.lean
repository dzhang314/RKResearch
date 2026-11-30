module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.ERK10RationalHostPivotScalars

set_option maxHeartbeats 2000000

theorem affineHostIdentity
    (c r tau k ell E0 E1 beta Gamma : Rat)
    (b : beta = 2*E1-c*E0)
    (g : Gamma = r*c*E0-2*tau*k)
    (h : c*tau*ell = r*c*E0-c*E1-2*tau*k) :
    2*c*tau*(k+r*ell) = (2*r-c)*Gamma-c*r*beta := by
  rw [b,g]
  calc
    _ = 2*c*tau*k + 2*r*(c*tau*ell) := by grind
    _ = _ := by rw [h]; grind

theorem reducedHeadRow
    (c r tau k ell E0 E1 rho prod beta Gamma : Rat)
    (b : beta = 2*E1-c*E0)
    (g : Gamma = r*c*E0-2*tau*k)
    (h : c*tau*ell = r*c*E0-c*E1-2*tau*k) :
    2*((E0*r*c*c-2*tau*k*c)*(c/2+rho*prod)
        +(-E0*r*c-E0*c*c+E1*c+2*tau*k-c*tau*ell)*prod
        +(-E1*r*c*c+tau*k*c*c))
      = 2*((c*rho-2)*Gamma+c*beta)*prod-r*c*c*beta := by
  rw [b,g,h]
  grind

theorem hostPivotNonzero
    (c r tau k ell beta Gamma rho prod : Rat)
    (hc : c ≠ 0) (hr : r ≠ 0) (ht : tau ≠ 0)
    (hs : c*rho-2 ≠ 0) (ha : k+r*ell ≠ 0)
    (hhost : 2*c*tau*(k+r*ell) = (2*r-c)*Gamma-c*r*beta)
    (hhead : 2*((c*rho-2)*Gamma+c*beta)*prod = r*c*c*beta) :
      (c*rho-2)*Gamma+c*beta ≠ 0 := by
  intro he
  have hb : beta = 0 := by rw [he] at hhead; grind
  have hg : Gamma = 0 := by rw [hb] at he; grind
  rw [hb, hg] at hhost
  grind

theorem earlyZeroLateSquare25 :
    ∀ i : Fin 30, ∀ s : Fin 25,
      let (a,b) : Int × Int := if i.val < 25 then (i.val,1) else (1,5*(i.val-25))
      (s.val * s.val : Int) % 25 ≠
          (3*(336*a^4-720*a^3*b+507*a^2*b^2-130*a*b^3+11*b^4)) % 25 := by
  decide +kernel

theorem betaNonzero
    (c r tau k ell beta Gamma rho prod : Rat)
    (hc : c ≠ 0) (hr : r ≠ 0) (ht : tau ≠ 0) (hp : prod ≠ 0)
    (hs : c*rho-2 ≠ 0) (ha : k+r*ell ≠ 0)
    (hhost : 2*c*tau*(k+r*ell) = (2*r-c)*Gamma-c*r*beta)
    (hhead : 2*((c*rho-2)*Gamma+c*beta)*prod = r*c*c*beta) :
    beta ≠ 0 := by
  have h := hostPivotNonzero c r tau k ell beta Gamma rho prod hc hr ht hs ha hhost hhead
  intro hb
  rw [hb] at hhead
  grind

theorem inheritedCancellation
    (c r tau tauStar rho beta Gamma prod A B : Rat)
    (hB : beta = B*(tau-tauStar))
    (hRho : tau*(c*rho-2) = A*(tau-tauStar))
    (hpaid : tau-tauStar ≠ 0)
    (h : 2*((c*rho-2)*Gamma+c*beta)*prod = r*c*c*beta) :
    2*(A*Gamma+c*B*tau)*prod = r*c*c*B*tau := by
  have h1 : 2*((tau*(c*rho-2))*Gamma+c*tau*beta)*prod = r*c*c*tau*beta := by
    calc
      _ = tau*(2*((c*rho-2)*Gamma+c*beta)*prod) := by grind
      _ = _ := by rw [h]; grind
  rw [hB,hRho] at h1
  have h2 : (tau-tauStar)*(2*(A*Gamma+c*B*tau)*prod-r*c*c*B*tau)=0 := by
    calc
      _ = (2*(A*(tau-tauStar)*Gamma+c*tau*(B*(tau-tauStar)))*prod)
            - r*c*c*tau*(B*(tau-tauStar)) := by grind
      _ = 0 := by rw [h1]; grind
  grind

theorem noZeroAtZeroTransport9 :
    ∀ i : Fin 12, ∀ j : Fin 9,
      let (a,b) : Int × Int := if i.val < 9 then (i.val,1) else (1,3*(i.val-9))
      (j.val*j.val : Int) % 9 ≠
          (3*(3776*a^8+10944*a^6*b^2+8928*a^4*b^4+1368*a^2*b^6+59*b^8)) % 9 := by
  decide +kernel

theorem noZeroAtCTransport9 :
    ∀ i : Fin 12, ∀ j : Fin 9,
      let (a,b) : Int × Int := if i.val < 9 then (i.val,1) else (1,3*(i.val-9))
      (j.val*j.val : Int) % 9 ≠
          (3*(1815451*a^8+6259040*a^7*b+9608792*a^6*b^2+
             8589056*a^5*b^3+4894688*a^4*b^4+1822976*a^3*b^5+
             433856*a^2*b^6+60416*a*b^7+3776*b^8)) % 9 := by
  decide +kernel

theorem osculatingCubicRootless17 :
    (∀ z : Fin 17, (13+z.val+5*z.val^2+4*z.val^3) % 17 ≠ 0) ∧
    (4 : Nat) % 17 ≠ 0 := by decide +kernel

#print axioms osculatingCubicRootless17
theorem seventhCubicRootless13 :
    (∀ z : Fin 13, (12+9*z.val+11*z.val^2+10*z.val^3) % 13 ≠ 0) ∧
    (10 : Nat) % 13 ≠ 0 := by decide +kernel

#print axioms seventhCubicRootless13
#print axioms betaNonzero
#print axioms inheritedCancellation
#print axioms noZeroAtZeroTransport9
#print axioms noZeroAtCTransport9
#print axioms affineHostIdentity
#print axioms reducedHeadRow
#print axioms hostPivotNonzero
#print axioms earlyZeroLateSquare25

end RKCert.ReviewedNative.ERK10RationalHostPivotScalars
