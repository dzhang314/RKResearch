module

public import RKCert.ReviewedNative.ScalarFibreGuardedContext

@[expose] public section

namespace RKResearch.Certified.Graded.ScalarFibreReduction.Guarded
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
local notation "val" => IntegerPolyRootReplay.eval
variable {n : ℕ} {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {p : ℤ} {D : ZP} {f : A→+*K} {q : A→+*Q}

theorem Context.realizes_solution (B : Context p D f q) {out inv : ZP} {y : K}
    (x : Fin n→K) (v : Fin n→ZP) (h : ∀i,Presented f q (x i) (val (v i) B.residue))
    (a b : Term n) (i c : Witness)
    (okInv : i.check p D [1] (.times (.atom inv) (b.substitute v))=true)
    (okCross : c.check p D [] (.minus (.times (.atom out) (b.substitute v)) (a.substitute v))=true)
    (equation : b.value x*y=a.value x) : Presented f q y (val out B.residue):=by
  have H:=i.identifies okInv B.residue B.characteristic B.vanishes
  have invq : val inv B.residue * b.value (fun j=>val (v j) B.residue)=1:=by
    simpa only [Packing.read,Term.at_residue,IntegerPolyRootReplay.eval,mul_zero,add_zero,Int.cast_one] using H
  have live : b.value x≠0:=(b.paired h).ne_zero_of_isUnit B.reflects (isUnit_iff_exists_inv'.mpr ⟨_,invq⟩)
  have value : y=a.value x/b.value x:=(eq_div_iff live).2 ((mul_comm _ _).trans equation)
  rw [value]
  exact rational_gate B.residue B.characteristic B.vanishes x v h B.reflects a b i c okInv okCross

end RKResearch.Certified.Graded.ScalarFibreReduction.Guarded
