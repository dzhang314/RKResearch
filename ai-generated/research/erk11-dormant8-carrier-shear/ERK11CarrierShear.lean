module

/-! Portable algebra for the literal two-carrier shear. The adjacent packet
earns the actual tableau premises and gives the rooted-entry proof. -/@[expose] public section
namespace RKResearch.ERK11CarrierShear
open Lean.Grind

def shear {R : Type} [CommRing R] (t x y : R) : R := x+t*(y-x)

theorem shearMulResidual {R : Type} [CommRing R] (t x y u v : R) :
    shear t (x*u) (y*v) - shear t x y * shear t u v =
      t*(1-t)*(y-x)*(v-u) := by unfold shear; grind

theorem shearMul {R : Type} [CommRing R] (t x y u v : R)
    (h : x=y ∨ u=v) : shear t (x*u) (y*v)=shear t x y * shear t u v := by
  rcases h with h|h <;> rw [h] <;> unfold shear <;> grind

theorem shearInverse {R : Type} [CommRing R] (t ti x y : R) (hu : t*ti=1) :
    shear ti x (shear t x y)=y := by
  unfold shear
  calc
    x+ti*(x+t*(y-x)-x)=x+(t*ti)*(y-x) := by grind
    _ = y := by rw [hu]; grind

structure Factor (R : Type) where
  grade : Nat
  early : R
  late : R

def grades {R : Type} : List (Factor R) → Nat
  | [] => 0
  | h::t => h.grade + grades t

theorem grade_le {R : Type} (f : Factor R) (xs : List (Factor R)) (hf : f∈xs) :
    f.grade ≤ grades xs := by
  induction xs with
  | nil => simp at hf
  | cons x xs ih =>
    simp only [List.mem_cons] at hf
    rcases hf with h|h
    · subst f; simp [grades]
    · have hh := ih h
      simp only [grades]
      omega

def earlyProd {R : Type} [CommRing R] : List (Factor R) → R
  | [] => 1
  | h::t => h.early * earlyProd t
def lateProd {R : Type} [CommRing R] : List (Factor R) → R
  | [] => 1
  | h::t => h.late * lateProd t
def shearedProd {R : Type} [CommRing R] (k : R) : List (Factor R) → R
  | [] => 1
  | h::t => shear k h.early h.late * shearedProd k t

theorem flatProd {R : Type} [CommRing R] (xs : List (Factor R))
    (hf : ∀ f∈xs, f.early=f.late) : earlyProd xs=lateProd xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hf x (by simp)
    have ht := ih (fun f h => hf f (by simp [h]))
    simp only [earlyProd,lateProd,hx,ht]

theorem gradedProductShear {R : Type} [CommRing R] (k : R) (xs : List (Factor R))
    (hG : grades xs < 18)
    (hf : ∀ f∈xs, f.grade<9 → f.early=f.late) :
    shear k (earlyProd xs) (lateProd xs)=shearedProd k xs := by
  induction xs with
  | nil => unfold shear earlyProd lateProd shearedProd; grind
  | cons x xs ih =>
    have hT : grades xs < 18 := by simp only [grades] at hG; omega
    have hFlat : ∀ f∈xs, f.grade<9 → f.early=f.late :=
      fun f hx hh => hf f (by simp [hx]) hh
    suffices hfEither : x.early=x.late ∨ earlyProd xs=lateProd xs by
      simp only [earlyProd,lateProd,shearedProd]
      rw [shearMul k _ _ _ _ hfEither, ih hT hFlat]
    by_cases hx : x.grade < 9
    · exact Or.inl (hf x (by simp) hx)
    · apply Or.inr
      apply flatProd
      intro f hh
      have hL := grade_le f xs hh
      simp only [grades] at hG
      exact hFlat f hh (by omega)

/-- Scaling the two ordinary coefficients inversely preserves the weighted contrast. -/
theorem invariantCoupling {R : Type} [CommRing R]
    (k ki b x y : R) (hu : k*ki=1) :
    (b*ki)*(shear k x y-x)=b*(y-x) := by
  unfold shear
  calc
    _ = b*(k*ki)*(y-x) := by grind
    _ = _ := by rw [hu]; grind

/-- A common normalization eliminates from the cross-multiplied pole read. -/
theorem poleFromTwoReads {R : Type} [CommRing R]
    (α γ ξ p₀ p₁ σ u v : R) (hξ : p₀=-p₁*ξ)
    (hu : u=α*γ*p₁) (hv : v=α*γ*(p₀+σ*p₁)) :
    v=u*(σ-ξ) := by rw [hξ] at hv; rw [hu,hv]; grind

theorem cubicFromTwoReads {R : Type} [CommRing R]
    (α γ p₁ k q₄ u v : R) (hk : p₁*k=q₄)
    (hu : u=α*γ*p₁) (hv : v=α*γ*q₄) : v=u*k := by
  rw [hu,hv,← hk]; grind

/-- Fully cleared product along the two actual carrier edges. -/
theorem carrierTwoHop {R : Type} [CommRing R]
    (θ u v f r w : R) (hIn : θ*u=f) (hOut : r*v=w*f) :
    θ*r*(v*u)=w*f^2 := by
  calc
    _ = (r*v)*(θ*u) := by grind
    _ = _ := by rw [hIn,hOut]; grind

/-- With opposite carrier weights, removing the late component while using the
same early read changes the output by the negative weighted true contrast. -/
theorem collapseOutput {R : Type} [CommRing R]
    (b early late rest : R) :
    rest-(rest+(-b)*early+b*late)=-b*(late-early) := by grind

/-- At the first possibly nonflat square the output discrepancy is linear
    in the shear even though the coordinatewise residual is quadratic. -/
theorem firstChangedSquare {R : Type} [CommRing R] (t ti b x y : R)
    (hu : t*ti=1) :
    (b*ti)*(shear t x y ^ 2-shear t (x^2) (y^2))=b*(t-1)*(y-x)^2 := by
  have h : shear t x y^2-shear t (x^2) (y^2)=t*(t-1)*(y-x)^2 := by
    unfold shear
    grind
  calc
    _ = b*(t*ti)*(t-1)*(y-x)^2 := by rw [h]; grind
    _ = _ := by rw [hu]; grind

end RKResearch.ERK11CarrierShear
#print axioms RKResearch.ERK11CarrierShear.shearMulResidual
#print axioms RKResearch.ERK11CarrierShear.gradedProductShear
#print axioms RKResearch.ERK11CarrierShear.shearInverse
#print axioms RKResearch.ERK11CarrierShear.invariantCoupling
#print axioms RKResearch.ERK11CarrierShear.poleFromTwoReads
#print axioms RKResearch.ERK11CarrierShear.cubicFromTwoReads
#print axioms RKResearch.ERK11CarrierShear.carrierTwoHop
#print axioms RKResearch.ERK11CarrierShear.collapseOutput
#print axioms RKResearch.ERK11CarrierShear.firstChangedSquare
