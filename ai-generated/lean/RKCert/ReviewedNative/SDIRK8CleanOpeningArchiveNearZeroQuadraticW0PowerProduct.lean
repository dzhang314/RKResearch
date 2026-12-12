module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PowerStep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Multiply two paid 33-slot powers of the same actual W=0
opening. Only the remainder tapes enter the four new checks;
old high carries and the canonical input are not re-evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open VerticalHistorical (i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_w0_power_mul_of_carries (a b : K) (ha : a^2=2) (hb : b^2=3)
    (k l base : ℕ) (p q remainder carry : QuadraticTimeTapes)
    (paidLeft : let v:=quadraticJetCentre b (quadraticLiteralJet a b)
      (X:K[X])^33∣C ((quadraticW0Den:K)^k)*v^k-quadraticTapeRead (X:K[X]) (C (a+b)) p)
    (paidRight : let v:=quadraticJetCentre b (quadraticLiteralJet a b)
      (X:K[X])^33∣C ((quadraticW0Den:K)^l)*v^l-quadraticTapeRead (X:K[X]) (C (a+b)) q)
    (fit : ∀ i : Fin 4,quadraticTapeCarryCheck base 33 p q remainder carry i=true) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    (X:K[X])^33∣C ((quadraticW0Den:K)^(k+l))*v^(k+l)-quadraticTapeRead (X:K[X]) (C (a+b)) remainder := by
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let m:=i38JetMk K 32
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  have h:=biquad_modulus_vanishes a b ha hb
  have quartic : (a+b)^4=10*(a+b)^2-1 := by
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat,eval₂_one,map_ofNat] at h
    linear_combination h
  let c:=m.comp (C:K→+*K[X])
  have rel : z^4=10*z^2-1 := by
    have e:=congrArg c quartic
    simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,c,RingHom.comp_apply,z] using e
  have nil : t^33=0 := i38_jet_mk_nil (K:=K) 32
  have read (d : ℕ) (s : QuadraticTimeTapes)
      (pd : (X:K[X])^33∣C ((quadraticW0Den:K)^d)*v^d-quadraticTapeRead (X:K[X]) (C (a+b)) s) :
      quadraticTapeRead t z s=m (C ((quadraticW0Den:K)^d)*v^d) := by
    change quadraticTapeRead (m (X:K[X])) (m (C (a+b))) s=_
    rw [←quadratic_tape_map]
    exact ((i38_jet_mk_eq_iff (n:=32) _ _).mpr pd).symm
  have rem : quadraticTapeRead t z remainder=m (quadraticTapeRead (X:K[X]) (C (a+b)) remainder) :=
    (quadratic_tape_map m (X:K[X]) (C (a+b)) remainder).symm
  have power : (C ((quadraticW0Den:K)^k)*v^k)*(C ((quadraticW0Den:K)^l)*v^l)=
      C ((quadraticW0Den:K)^(k+l))*v^(k+l) := by
    rw [pow_add (quadraticW0Den:K) k l,pow_add v k l,map_mul]
    ring
  have e:=quadratic_tape_mul_of_carry t z base 33 p q remainder carry rel nil fit
  rw [read k p paidLeft,read l q paidRight,rem,←map_mul,power] at e
  exact (i38_jet_mk_eq_iff (n:=32) _ _).mp e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
