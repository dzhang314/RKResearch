module

/-! Portable cleared scalar identities and the rational Legendre Gram.
The numerical tableau, real inertia, and width-box transfers are in the note. -/@[expose] public section
namespace RKResearch.ERK11Dormant8EffectiveMass
open Lean.Grind

theorem interceptRow {R : Type} [CommRing R]
    (f g c e : R) (hf : (g-f)*c=g) (hg : (g-f)*e= -f) :
    (g-f)*(c+e)=g-f ∧ (g-f)*(c*f+e*g)=0 := by
  constructor
  · calc
      _ = (g-f)*c+(g-f)*e := by grind
      _ = _ := by rw [hf,hg]; grind
  · calc
      _ = ((g-f)*c)*f+((g-f)*e)*g := by grind
      _ = _ := by rw [hf,hg]; grind

/-- The pair determinant reduces to a single nonzero ordinary product. -/
theorem twoStateGram {R : Type} [CommRing R] (u v f g : R) :
    (u+v)*(u*f^2+v*g^2)-(u*f+v*g)^2=u*v*(f-g)^2 := by grind

/-- The scalar and response lines in the two-state form are orthogonal, and
the scalar line has norm equal to the cleared effective mass. -/
theorem responseSplit {R : Type} [CommRing R]
    (u v f g nu mu : R) (hp : nu=u*f+v*g) (hq : mu=u*f^2+v*g^2) :
    u*f*(mu-nu*f)+v*g*(mu-nu*g)=0 ∧
    u*(mu-nu*f)^2+v*(mu-nu*g)^2=mu*((u+v)*mu-nu^2) := by
  rw [hp,hq]
  constructor <;> grind

/-- The inexact-terminal-free left/dormant rank gate is division-free. -/
theorem leftDormantRankLaw {R : Type} [CommRing R]
    (D pa ps ta ts kaa kss kas k0a k0s : R)
    (hRank : D*(ps^2*(ta-kaa)+2*pa*ps*kas+pa^2*(ts-kss)) =
      (ps*(-k0a)+pa*k0s)^2) :
    D*(ps^2*ta+pa^2*ts) =
      D*(ps^2*kaa-2*pa*ps*kas+pa^2*kss)+(pa*k0s-ps*k0a)^2 := by
  calc
    _ = D*(ps^2*kaa-2*pa*ps*kas+pa^2*kss) +
        D*(ps^2*(ta-kaa)+2*pa*ps*kas+pa^2*(ts-kss)) := by grind
    _ = _ := by rw [hRank]; grind

def shifted : Array (Array Int) := #[
  #[1,0,0,0,0,0], #[-1,2,0,0,0,0], #[1,-6,6,0,0,0],
  #[-1,12,-30,20,0,0], #[1,-20,90,-140,70,0], #[-1,30,-210,560,-630,252]]
def coeff (i j : Nat) : Int := ((shifted[i]?).getD #[])[j]?.getD 0
def entry (i j : Nat) : Int := (List.range 6).foldl
    (fun v k => v+(List.range 6).foldl
      (fun u l => u+coeff i k*coeff j l*(27720/Int.ofNat (1+k+l))) 0) 0

set_option maxRecDepth 8500 in
set_option maxHeartbeats 0 in
theorem exactLegendreGram :
    (List.range 6).all (fun i => (List.range 6).all (fun j =>
      (entry i j == (if i=j then 27720/Int.ofNat (2*i+1) else 0)))) = true := by decide

theorem residueFailures :
    ((11*27-14^2:Int)%37)=27 ∧ ((11*12-14^2:Int)%29)=23 := by decide

end RKResearch.ERK11Dormant8EffectiveMass
#print axioms RKResearch.ERK11Dormant8EffectiveMass.interceptRow
#print axioms RKResearch.ERK11Dormant8EffectiveMass.twoStateGram
#print axioms RKResearch.ERK11Dormant8EffectiveMass.responseSplit
#print axioms RKResearch.ERK11Dormant8EffectiveMass.leftDormantRankLaw
#print axioms RKResearch.ERK11Dormant8EffectiveMass.exactLegendreGram
#print axioms RKResearch.ERK11Dormant8EffectiveMass.residueFailures
