module

public import RKCert.ReviewedNative.ScalarFibreGuardedContext

@[expose] public section
namespace RKResearch.Certified.Graded.ScalarFibreReduction.Guarded
open IntegerPolyRootReplay
local notation "val" => IntegerPolyRootReplay.eval
variable {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {p : ℤ} {D : ZP}
variable {f : A→+*K} {q : A→+*Q} {n : ℕ}

theorem Context.nil (B : Context p D f q) : ∀i : Fin 0,
    Presented f q ((![] : Fin 0→K) i) (val ((![] : Fin 0→ZP) i) B.residue):=fun i=>Fin.elim0 i

theorem Context.cons (B : Context p D f q) {x : K} {z : ZP} {xs : Fin n→K} {zs : Fin n→ZP}
    (head : Presented f q x (val z B.residue))
    (tail : ∀i,Presented f q (xs i) (val (zs i) B.residue)) :
    ∀i,Presented f q (Matrix.vecCons x xs i) (val (Matrix.vecCons z zs i) B.residue):=
  Fin.cases head tail

theorem Context.indeterminate (B : Context p D f q) :
    Presented f q B.physical (val [0,1] B.residue):=by
  simpa only [IntegerPolyRootReplay.eval,Int.cast_zero,Int.cast_one,mul_zero,add_zero,mul_one,zero_add] using B.seed

end RKResearch.Certified.Graded.ScalarFibreReduction.Guarded
