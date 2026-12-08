module

public import RKCert.ReviewedNative.GradedTwoClockOrderedCross
public import RKCert.ReviewedNative.SmallProjectiveCubicCut
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.GradedPathHeight.MiddlePencil
open SmallProjectiveCubicCut

variable {R S : Type*} [CommRing R] [CommRing S]

def twoMap (f : R →+* S) (a : Two R) : Two S := fun i j => f (a i j)

theorem detTwo_twoMap (f : R →+* S) (a : Two R) :
    detTwo (twoMap f a) = f (detTwo a) := by
  simp only [detTwo,twoMap,map_mul,map_sub]

theorem polar_twoMap (f : R →+* S) (a t : Two R) :
    polar (twoMap f a) (twoMap f t) = f (polar a t) := by
  simp only [polar,twoMap,map_mul,map_add,map_sub]

theorem Gates.map (f : R →+* S) {m c t : Two R} (h : Gates m c t) :
    Gates (twoMap f m) (twoMap f c) (twoMap f t) := by
  constructor
  · rw [detTwo_twoMap,h.strict,map_zero]
  · rw [polar_twoMap,h.mixedMass,map_zero]
  · rw [polar_twoMap,h.mixedClock,map_zero]

theorem gates_of_injective_map (f : R →+* S) (inj : Function.Injective f)
    {m c t : Two R} (h : Gates (twoMap f m) (twoMap f c) (twoMap f t)) :
    Gates m c t := by
  constructor
  · apply inj
    rw [map_zero,←detTwo_twoMap]
    exact h.strict
  · apply inj
    rw [map_zero,←polar_twoMap]
    exact h.mixedMass
  · apply inj
    rw [map_zero,←polar_twoMap]
    exact h.mixedClock

theorem detTwo_orderedScaleTable (t : Two R) (k : R) (r s : Bool → R) :
    detTwo (orderedScaleTable k r s t) =
      (k^2*r false*r true*s false*s true)*detTwo t := by
  unfold detTwo orderedScaleTable
  ring

theorem polar_orderedScaleTable (a t : Two R) (k l : R) (r s : Bool → R) :
    polar (orderedScaleTable l r s a) (orderedScaleTable k r s t) =
      (k*l*r false*r true*s false*s true)*polar a t := by
  unfold polar orderedScaleTable
  ring

theorem Gates.scale {m c t : Two R} (h : Gates m c t)
    (k l : R) (r s : Bool → R) :
    Gates (orderedScaleTable l r s m) (orderedScaleTable l r s c)
      (orderedScaleTable k r s t) := by
  constructor
  · rw [detTwo_orderedScaleTable,h.strict,mul_zero]
  · rw [polar_orderedScaleTable,h.mixedMass,mul_zero]
  · rw [polar_orderedScaleTable,h.mixedClock,mul_zero]

theorem gates_of_ordered_scale [IsDomain R] {m c t : Two R} {k l : R}
    {r s : Bool → R} (nk : k≠0) (nl : l≠0)
    (nr : ∀ i,r i≠0) (ns : ∀ i,s i≠0)
    (h : Gates (orderedScaleTable l r s m) (orderedScaleTable l r s c)
      (orderedScaleTable k r s t)) : Gates m c t := by
  have dz : k^2*r false*r true*s false*s true≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 nk) (nr false)) (nr true)) (ns false)) (ns true)
  have mz : k*l*r false*r true*s false*s true≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero nk nl) (nr false)) (nr true)) (ns false)) (ns true)
  have a:=h.strict
  have b:=h.mixedMass
  have c':=h.mixedClock
  rw [detTwo_orderedScaleTable] at a
  rw [polar_orderedScaleTable] at b c'
  exact ⟨(mul_eq_zero.mp a).resolve_left dz,(mul_eq_zero.mp b).resolve_left mz,
    (mul_eq_zero.mp c').resolve_left mz⟩

theorem gates_of_strict_scale [IsDomain R] {m c t : Two R} {k : R}
    (nk : k≠0) (h : Gates m c (fun i j => k*t i j)) : Gates m c t := by
  have d : detTwo (fun i j => k*t i j)=k^2*detTwo t := by unfold detTwo; ring
  have p (a : Two R) : polar a (fun i j => k*t i j)=k*polar a t := by
    unfold polar
    ring
  have e:=h.strict
  have f:=h.mixedMass
  have g:=h.mixedClock
  rw [d] at e
  rw [p] at f g
  exact ⟨(mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 nk),
    (mul_eq_zero.mp f).resolve_left nk,(mul_eq_zero.mp g).resolve_left nk⟩

def pairActive (p : Pair R) : Prop := p.x≠0 ∨ p.z≠0

def scaleProjectivePair (k : R) (p : Pair R) : Pair R := ⟨k*p.x,k*p.z⟩

private theorem pair_fields {p q : Pair R} (hx : p.x=q.x) (hz : p.z=q.z) : p=q := by
  cases p
  cases q
  cases hx
  cases hz
  rfl

/-- Over a field the two nonzero pairs with the same cross-product
are proportional by a nonzero scalar, including at infinity. -/
theorem pair_cross_scale {F : Type*} [Field F] {p q : Pair F}
    (hp : pairActive p) (hq : pairActive q) (cross : p.x*q.z=p.z*q.x) :
    ∃ k : F,k≠0 ∧ p=scaleProjectivePair k q := by
  change p.x≠0 ∨ p.z≠0 at hp
  change q.x≠0 ∨ q.z≠0 at hq
  rcases hq with nx|nz
  · have px : p.x≠0 := by
      intro gone
      have eq:=cross
      rw [gone,zero_mul] at eq
      rcases hp with h|h
      · exact h gone
      · exact h ((mul_eq_zero.mp eq.symm).resolve_right nx)
    let k:=p.x/q.x
    have hk : k≠0 := div_ne_zero px nx
    have hx : k*q.x=p.x := div_mul_cancel₀ _ nx
    have hz : p.z=k*q.z := by
      apply mul_right_cancel₀ nx
      calc
        _=p.x*q.z:=cross.symm
        _=(k*q.x)*q.z:=by rw [hx]
        _=_:=by ring
    exact ⟨k,hk,pair_fields hx.symm hz⟩
  · have pz : p.z≠0 := by
      intro gone
      have eq:=cross
      rw [gone,zero_mul] at eq
      rcases hp with h|h
      · exact h ((mul_eq_zero.mp eq).resolve_right nz)
      · exact h gone
    let k:=p.z/q.z
    have hk : k≠0 := div_ne_zero pz nz
    have hz : k*q.z=p.z := div_mul_cancel₀ _ nz
    have hx : p.x=k*q.x := by
      apply mul_right_cancel₀ nz
      calc
        _=p.z*q.x:=cross
        _=(k*q.z)*q.x:=by rw [hz]
        _=_:=by ring
    exact ⟨k,hk,pair_fields hx hz.symm⟩

/-- The second coordinate is the homogenizing coordinate. No
assumption of a finite projective point is implicit. -/
theorem affine_or_infinity {F : Type*} [Field F] (p : Pair F)
    (hp : pairActive p) :
    (∃ a k : F,k≠0 ∧ p=scaleProjectivePair k ⟨a,1⟩) ∨
      (∃ k : F,k≠0 ∧ p=scaleProjectivePair k ⟨1,0⟩) := by
  change p.x≠0 ∨ p.z≠0 at hp
  by_cases h : p.z=0
  · have nx : p.x≠0 := hp.resolve_right (fun z=>z h)
    exact Or.inr ⟨p.x,nx,pair_fields (by simp [scaleProjectivePair]) (by simp [scaleProjectivePair,h])⟩
  · refine Or.inl ⟨p.x/p.z,p.z,h,pair_fields ?_ ?_⟩
    · change p.x=p.z*(p.x/p.z)
      rw [mul_comm,div_mul_cancel₀ _ h]
    · simp [scaleProjectivePair]

def pairCoordinate (p : Pair R) : Bool → R
  | false => p.z
  | true => p.x

def projectiveOuter (p q : Pair R) : Two R := fun i j=>pairCoordinate p i*pairCoordinate q j

/-- Every nonzero rank-one two-table is an actual outer product of
two active projective pairs. The pivot can be any nonzero entry. -/
theorem rank_one_outer {F : Type*} [Field F] (t : Two F) (rank : detTwo t=0)
    (live : ∃ i j,t i j≠0) :
    ∃ p q : Pair F,pairActive p ∧ pairActive q ∧ t=projectiveOuter p q := by
  obtain ⟨i0,j0,nz⟩:=live
  let p : Pair F:=⟨t true j0,t false j0⟩
  let q : Pair F:=⟨t i0 true/t i0 j0,t i0 false/t i0 j0⟩
  have pa : pairActive p := by
    cases i0
    · exact Or.inr nz
    · exact Or.inl nz
  have qa : pairActive q := by
    cases j0
    · right
      change t i0 false/t i0 false≠0
      rw [div_self nz]
      exact one_ne_zero
    · left
      change t i0 true/t i0 true≠0
      rw [div_self nz]
      exact one_ne_zero
  have rect (i j : Bool) : t i0 j0*t i j=t i j0*t i0 j := by
    have cross : t false false*t true true=t false true*t true false := by
      simpa only [detTwo,sub_eq_zero] using rank
    cases i0 <;> cases j0 <;> cases i <;> cases j <;>
      simp_all [mul_comm]
  refine ⟨p,q,pa,qa,?_⟩
  funext i j
  have eq : t i j=t i j0*(t i0 j/t i0 j0) := by
    rw [←mul_div_assoc]
    apply (eq_div_iff nz).mpr
    exact (mul_comm _ _).trans (rect i j)
  cases i <;> cases j <;> exact eq

end RKResearch.Certified.GradedPathHeight.MiddlePencil
