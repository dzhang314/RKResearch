module

public import RKCert.ReviewedNative.SDIRK8LegendreHomogeneousRatio
public import RKCert.ReviewedNative.SDIRK8OriginalLegendreCofactor

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Uncancelled
open SmallProjectiveCubicCut Interpolation MidpointFour

/-- Eliminating the shared quadratic coefficient does not require either
Cramer numerator or denominator to be nonzero. -/
theorem eliminate_coefficient {R : Type*} [CommRing R] (e q₁ q₂ L z a B p d : R)
    (stage : L=z*(a+B*z)) (cal : p=e*a+B*d) (rat : q₂=B*q₁) :
    q₁*(e*L-z*p)+q₂*z*(d-e*z)=0 := by rw [stage,cal,rat];ring

/-- The next elimination likewise need not divide by the fourth-stage slope.
This is intentionally the *uncancelled* equation. -/
theorem eliminate_stage {R : Type*} [CommRing R] (e q₁ q₂ L z p d U V : R)
    (stage : q₁*(e*L-z*p)+q₂*z*(d-e*z)=0) (localLaw : V*z=U) :
    q₁*(e*L*V^2-U*V*p)+q₂*U*(d*V-e*U)=0 := by
  rw [←localLaw];linear_combination V^2*stage

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def matrixRow (g u v : K) :=
  Pencil.row (coefP false g u) (coefD false g u) (coefP true g v) (coefD true g v)

def q₁ (g u v : K) := let r:=matrixRow g u v; Segre.minor1 (r 0) (r 1) (r 2)
def q₂ (g u v : K) := let r:=matrixRow g u v; Segre.minor2 (r 0) (r 1) (r 2)

/-- Every actual stage satisfies the same homogeneous quartic. It is a necessary
condition even at minor rank loss (when it may become vacuous). -/
theorem physical_quartic (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (dirty : ∀i,monomialStageDefect A 1 i≠0) (i : Fin s) :
    let u:=F.t/g;let v:=F.u/g
    let z:=normalizedDefect A g i;let c:=nodes A i
    q₁ g u v*(mass g u*gauss c-z*polynomial (coefP false g u) c)+
      q₂ g u v*z*(polynomial (coefD false g u) c-mass g u*z)=0 := by
  let u:=F.t/g;let v:=F.u/g
  let e:=F.ends o lo ng hd
  obtain ⟨kf,sf⟩:=forward_defects F o lo ng hd e
  obtain ⟨kr,_,lam,_,_,sr⟩:=reverse_defects F o lo ng hd e (dirty _)
  have df (j : Fin 3) : localDefect u j≠0 := by
    rw [←sf];exact div_ne_zero (dirty _) (pow_ne_zero _ ng)
  have dr (j : Fin 3) : localDefect v j≠0 := by
    intro z
    have eq:=sr j
    rw [z,mul_zero] at eq
    exact div_ne_zero (dirty _) (pow_ne_zero _ ng) eq
  obtain ⟨a,b,c,B,all⟩:=normalized_factor o F.width.le lo ng hd dirty
  let coeff : Fin 3→K:=![a,b,c]
  have front (j : Fin 3) : gauss (point false g (g*u) j)=(1*localDefect u j)*
      (polynomial coeff (point false g (g*u) j)+B*(1*localDefect u j)) := by
    rw [←(original_clocks F o lo ng hd e j).1,←sf,one_mul]
    exact all _
  have rear (j : Fin 3) : gauss (point true g (g*v) j)=(lam*localDefect v j)*
      (polynomial coeff (point true g (g*v) j)+B*(lam*localDefect v j)) := by
    rw [←(original_clocks F o lo ng hd e j).2,←sr]
    exact all _
  have cf (j : Fin 3) : coefP false g u j=mass g u*coeff j+B*coefD false g u j := by
    simpa only [one_mul,one_pow] using common_quadratic false g u 1 B coeff kf front j
  have cr:=common_quadratic true g v lam B coeff kr rear
  have mf:=local_mass_ne ng (div_ne_zero e.live_front ng) kf (df 1) (df 2)
  have mr:=local_mass_ne ng (div_ne_zero e.live_rear ng) kr (dr 1) (dr 2)
  have ratio : q₂ g u v=B*q₁ g u v:=Pencil.middle_relation mf mr B lam coeff _ _ _ _ cf cr
  have p (x : K) : polynomial (coefP false g u) x=mass g u*polynomial coeff x+B*polynomial (coefD false g u) x := by
    unfold polynomial
    rw [cf 0,cf 1,cf 2]
    ring
  exact eliminate_coefficient _ _ _ _ _ _ _ _ _ (all i) (p (nodes A i)) ratio

end RKResearch.Certified.Graded.DepthNine.Legendre.Uncancelled
