module

public import RKCert.ReviewedNative.IntegerKroneckerCircuit

@[expose] public section

/-! Fixing the first variable of an existing integer circuit
leaves a single-variable packed expression. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Kronecker

def fixedFirst (g : ℤ) : Circuit→Packing.Expr
  | .atom p=>.atom [IntegerPolyRootReplay.eval p g]
  | .y=>.atom [0,1]
  | .add p q=>.plus (fixedFirst g p) (fixedFirst g q)
  | .sub p q=>.minus (fixedFirst g p) (fixedFirst g q)
  | .mul p q=>.times (fixedFirst g p) (fixedFirst g q)

theorem fixedFirst_value {R : Type*} [CommRing R] (g : ℤ) (v : R) (p : Circuit) :
    Packing.read v (fixedFirst g p)=value (g:R) v p := by
  induction p with
  | atom p =>
    have h:=map_horner (Int.castRingHom R) g p
    simpa only [fixedFirst,Packing.read,value,IntegerPolyRootReplay.eval,mul_zero,add_zero,
      Int.coe_castRingHom] using h
  | y => simp [fixedFirst,Packing.read,value,IntegerPolyRootReplay.eval]
  | add p q hp hq => simp only [fixedFirst,Packing.read,value,hp,hq]
  | sub p q hp hq => simp only [fixedFirst,Packing.read,value,hp,hq]
  | mul p q hp hq => simp only [fixedFirst,Packing.read,value,hp,hq]

end RKResearch.Certified.IntegerPolyRootReplay.Kronecker
