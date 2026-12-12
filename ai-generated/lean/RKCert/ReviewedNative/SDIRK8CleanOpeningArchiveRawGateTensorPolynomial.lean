module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawGateTensorGuarded
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! The polynomial identity retains its sign and constant even
at the vertical centers. Only the generic indeterminates in the
characteristic-zero fraction field are assumed guarded. Evaluate
back over any coefficient ring before taking the center. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
open RegularClock RegularClock.KroneckerSource SmallProjectiveCubicCut ArchiveQ0
open IntegerPolyRootReplay
open MvPolynomial

private theorem nested_tensor_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (a : R) (p : List R) :
    f (horner a p)=horner (f a) (p.map f) := by
  induction p with
  | nil=>exact map_zero f
  | cons b p ih=>simp only [horner,List.map_cons,map_add,map_mul,ih]

private theorem tensor_value_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (g a b : R) (p : List (List ZP)) :
    f (tensorValue g a b p)=tensorValue (f g) (f a) (f b) p := by
  simp only [tensorValue,nested_tensor_map,List.map_map,Function.comp_def,Kronecker.map_horner f]

private theorem rear_guard_ring_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (v : R) : f (rearGuard v)=rearGuard (f v) := by
  simp [rearGuard,map_ofNat]

private abbrev ClockVars := MvPolynomial (Fin 3) ℤ

private theorem free_var_minus_nat (i : Fin 3) (n : ℕ) :
    (X i : ClockVars)-n≠0 := by
  intro e
  let f : ClockVars→+ℤ:=coeffAddMonoidHom (Finsupp.single i 1)
  have h:=congrArg f e
  have nz : Finsupp.single i 1≠(0:Fin 3→₀ℕ) := Finsupp.single_ne_zero.mpr Nat.one_ne_zero
  have c : (n:ClockVars)=C (n:ℤ) := (map_natCast (C : ℤ→+*ClockVars) n).symm
  rw [c,map_sub,map_zero] at h
  change ((X i : ClockVars).coeff (Finsupp.single i 1))-(C (n:ℤ) : ClockVars).coeff (Finsupp.single i 1)=0 at h
  rw [coeff_X_same,coeff_C_of_ne_zero nz,sub_zero] at h
  exact one_ne_zero h

private theorem free_rear_guard (i : Fin 3) : rearGuard (X i : ClockVars)≠0 := by
  change ((X i : ClockVars)^3)*((X i : ClockVars)-1)^2*((X i : ClockVars)-2)≠0
  have a : (X i : ClockVars)-1≠0 := by simpa only [Nat.cast_one] using free_var_minus_nat i 1
  have b : (X i : ClockVars)-2≠0 := by simpa only [Nat.cast_ofNat] using free_var_minus_nat i 2
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (MvPolynomial.X_ne_zero i)) (pow_ne_zero 2 a)) b

private theorem raw_gate_tensor_free :
    let g : ClockVars:=X 0
    let u : ClockVars:=X 1
    let v : ClockVars:=X 2
    rawGate g u v=(2:ClockVars)^46*7^4*g^6*
      tensorValue g (u+v) (u*v) SymmetricSource.coefficients := by
  let g : ClockVars:=X 0
  let u : ClockVars:=X 1
  let v : ClockVars:=X 2
  let K:=FractionRing ClockVars
  let f : ClockVars→+*K:=algebraMap ClockVars K
  have fi : Function.Injective f := IsFractionRing.injective ClockVars K
  have live {b : ClockVars} (h : b≠0) : f b≠0 := by
    intro bad
    exact h (fi (bad.trans (map_zero f).symm))
  have ng : f g≠0 := live (MvPolynomial.X_ne_zero (0:Fin 3))
  have gu : rearGuard (f u)≠0 := by
    rw [←rear_guard_ring_map]
    exact live (free_rear_guard 1)
  have gv : rearGuard (f v)≠0 := by
    rw [←rear_guard_ring_map]
    exact live (free_rear_guard 2)
  have guard : ratioGuard (f g) (f u) (f v)≠0 := by
    simpa only [ratioGuard,rearGuard,mul_assoc] using
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 ng) gu) gv)
  change rawGate g u v=(2:ClockVars)^46*7^4*g^6*tensorValue g (u+v) (u*v) SymmetricSource.coefficients
  apply fi
  simpa only [raw_gate_map,map_mul,map_pow,map_add,map_ofNat,tensor_value_map] using
    raw_gate_tensor_guarded (f g) (f u) (f v) ng guard

/-- No guard or nonzero/characteristic-zero assumption on the
actual evaluation ring. The generic field equality has been
descended to the polynomial ring before evaluation. -/
theorem raw_gate_tensor_polynomial {R : Type*} [CommRing R] (g u v : R) :
    rawGate g u v=(2:R)^46*7^4*g^6*tensorValue g (u+v) (u*v) SymmetricSource.coefficients := by
  let f : ClockVars→+*R:=eval₂Hom (Int.castRingHom R) (![g,u,v] : Fin 3→R)
  have g' : f (X 0)=g := eval₂Hom_X' (Int.castRingHom R) _ 0
  have u' : f (X 1)=u := eval₂Hom_X' (Int.castRingHom R) _ 1
  have v' : f (X 2)=v := eval₂Hom_X' (Int.castRingHom R) _ 2
  have e : rawGate (X 0 : ClockVars) (X 1) (X 2)=(2:ClockVars)^46*7^4*(X 0)^6*
      tensorValue (X 0) (X 1+X 2) (X 1*X 2) SymmetricSource.coefficients := raw_gate_tensor_free
  have h:=congrArg f e
  simpa only [raw_gate_map,map_mul,map_pow,map_add,map_ofNat,tensor_value_map,g',u',v'] using h

theorem raw_gate_center_zero_tensor {R : Type*} [CommRing R] (g u : R) :
    rawGate g u (0:R)=(2:R)^46*7^4*g^6*tensorValue g u 0 SymmetricSource.coefficients := by
  simpa only [add_zero,mul_zero] using raw_gate_tensor_polynomial g u (0:R)

theorem raw_gate_center_one_tensor {R : Type*} [CommRing R] (g u : R) :
    rawGate g u (1:R)=(2:R)^46*7^4*g^6*tensorValue g (u+1) u SymmetricSource.coefficients := by
  simpa only [mul_one] using raw_gate_tensor_polynomial g u (1:R)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
