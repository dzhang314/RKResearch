module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceOpeningQuotient
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0StrictBank
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two linear factors of the W=0 clock jet. The coefficient
stencil acts only on the four radical limbs. No time polynomial
is multiplied, and both inputs are the original opening prefixes. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open IntegerPolyRootReplay (ZP eval eval_add eval_sub eval_scale)

def quadraticClockJetOmegaTape (p : QuadraticTimeTapes) : QuadraticTimeTapes :=
  ![IntegerPolyRootReplay.sub (IntegerPolyRootReplay.scale (-1) (p 1)) (p 3),
    IntegerPolyRootReplay.sub (IntegerPolyRootReplay.scale (-9) (p 0)) (p 2),
    IntegerPolyRootReplay.add (p 1) (IntegerPolyRootReplay.scale 9 (p 3)),
    IntegerPolyRootReplay.add (p 0) (p 2)]

def quadraticClockJetSTape (p : QuadraticTimeTapes) : QuadraticTimeTapes :=
  fun j=>IntegerPolyRootReplay.add (IntegerPolyRootReplay.scale 12 (p j))
    (IntegerPolyRootReplay.scale 4 (quadraticClockJetOmegaTape p j))

def quadraticClockJetBTape (p q : QuadraticTimeTapes) : QuadraticTimeTapes :=
  fun j=>IntegerPolyRootReplay.add
    (IntegerPolyRootReplay.sub (IntegerPolyRootReplay.scale 26 (q j))
      (IntegerPolyRootReplay.scale 4 (p j))) (quadraticClockJetOmegaTape p j)

def quadraticW0ClockJetSComputed : QuadraticTimeTapes :=
  quadraticClockJetSTape (quadraticTapePrefix 21 quadraticW0R0SmallTape)

def quadraticW0ClockJetBComputed : QuadraticTimeTapes :=
  quadraticClockJetBTape (quadraticTapePrefix 21 quadraticW0R0SmallTape)
    (quadraticTapePrefix 21 quadraticW0R1SmallTape)

def QuadraticW0ClockJetLinearLimbFit (j : Fin 4) (s b : ZP) : Prop :=
  quadraticW0ClockJetSComputed j=s ∧ quadraticW0ClockJetBComputed j=b

section Read
variable {R : Type*} [CommRing R]

private theorem clock_jet_omega_tape_read (t z : R) (rel : z^4=10*z^2-1)
    (p : QuadraticTimeTapes) :
    (z^3-9*z)*quadraticTapeRead t z p=quadraticTapeRead t z (quadraticClockJetOmegaTape p) := by
  change _=
    eval (IntegerPolyRootReplay.sub (IntegerPolyRootReplay.scale (-1) (p 1)) (p 3)) t+
    eval (IntegerPolyRootReplay.sub (IntegerPolyRootReplay.scale (-9) (p 0)) (p 2)) t*z+
    eval (IntegerPolyRootReplay.add (p 1) (IntegerPolyRootReplay.scale 9 (p 3))) t*z^2+
    eval (IntegerPolyRootReplay.add (p 0) (p 2)) t*z^3
  simp only [quadraticTapeRead,eval_add,eval_sub,eval_scale,Int.cast_neg,Int.cast_one,
    Int.cast_ofNat,neg_one_mul]
  exact quadratic_r0_omega_stencil z _ _ _ _ rel

private theorem clock_jet_s_tape_read (t z : R) (rel : z^4=10*z^2-1)
    (p : QuadraticTimeTapes) :
    (12+4*(z^3-9*z))*quadraticTapeRead t z p=quadraticTapeRead t z (quadraticClockJetSTape p) := by
  have e (j : Fin 4) : eval (quadraticClockJetSTape p j) t=
      12*eval (p j) t+4*eval (quadraticClockJetOmegaTape p j) t := by
    simp only [quadraticClockJetSTape,eval_add,eval_scale,Int.cast_ofNat]
  calc
    _=12*quadraticTapeRead t z p+4*quadraticTapeRead t z (quadraticClockJetOmegaTape p) := by
      rw [←clock_jet_omega_tape_read t z rel p]
      ring
    _=_ := by simp only [quadraticTapeRead,e]; ring

private theorem clock_jet_b_tape_read (t z : R) (rel : z^4=10*z^2-1)
    (p q : QuadraticTimeTapes) :
    2*(13*quadraticTapeRead t z q)-(4-(z^3-9*z))*quadraticTapeRead t z p=
      quadraticTapeRead t z (quadraticClockJetBTape p q) := by
  have e (j : Fin 4) : eval (quadraticClockJetBTape p q j) t=
      26*eval (q j) t-4*eval (p j) t+eval (quadraticClockJetOmegaTape p j) t := by
    simp only [quadraticClockJetBTape,eval_add,eval_sub,eval_scale,Int.cast_ofNat]
  calc
    _=26*quadraticTapeRead t z q-4*quadraticTapeRead t z p+
      quadraticTapeRead t z (quadraticClockJetOmegaTape p) := by
      rw [←clock_jet_omega_tape_read t z rel p]
      ring
    _=_ := by simp only [quadraticTapeRead,e]; ring

theorem quadratic_w0_clock_jet_linear_computed_read (t z : R) (rel : z^4=10*z^2-1) :
    let Q:=quadraticW0I3IncidenceOpeningQ 21 t z
    (12+4*(z^3-9*z))*Q 0=quadraticTapeRead t z quadraticW0ClockJetSComputed ∧
      2*Q 1-(4-(z^3-9*z))*Q 0=quadraticTapeRead t z quadraticW0ClockJetBComputed := by
  exact ⟨clock_jet_s_tape_read t z rel (quadraticTapePrefix 21 quadraticW0R0SmallTape),
    clock_jet_b_tape_read t z rel (quadraticTapePrefix 21 quadraticW0R0SmallTape)
      (quadraticTapePrefix 21 quadraticW0R1SmallTape)⟩

theorem quadratic_w0_clock_jet_linear_read (t z : R) (rel : z^4=10*z^2-1)
    (s b : QuadraticTimeTapes) (fit : ∀ j, QuadraticW0ClockJetLinearLimbFit j (s j) (b j)) :
    let Q:=quadraticW0I3IncidenceOpeningQ 21 t z
    (12+4*(z^3-9*z))*Q 0=quadraticTapeRead t z s ∧
      2*Q 1-(4-(z^3-9*z))*Q 0=quadraticTapeRead t z b := by
  have hs : quadraticW0ClockJetSComputed=s := funext (fun j=>(fit j).1)
  have hb : quadraticW0ClockJetBComputed=b := funext (fun j=>(fit j).2)
  simpa only [hs,hb] using quadratic_w0_clock_jet_linear_computed_read t z rel

end Read
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
