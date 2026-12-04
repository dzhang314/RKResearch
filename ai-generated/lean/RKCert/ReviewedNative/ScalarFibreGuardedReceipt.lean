module

public import RKCert.ReviewedNative.ScalarFibreGuardedTerm

@[expose] public section

/-! Soundness of a short-residue straight-line gate. Every quotient
requires both a certified inverse in the entire residue ring and an
independently checked cross product with the claimed normalized value. -/
namespace RKResearch.Certified.Graded.ScalarFibreReduction.Guarded
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
local notation "val" => IntegerPolyRootReplay.eval

structure Witness where
  quotient : ZP
  correction : ZP
  base : ℕ

def Witness.check (c : Witness) (p : ℤ) (D target : ZP) (e : Expr) :=
  ReducedNumerator.certified p D target [1] c.quotient c.correction e c.base

theorem Witness.identifies {Q : Type*} [CommRing Q] (c : Witness) {p : ℤ} {D target : ZP} {e : Expr}
    (ok : c.check p D target e=true) (g : Q) (char : (p:Q)=0) (root : val D g=0) :
    Packing.read g e=val target g:=by
  have h:=ReducedNumerator.link p D target [1] c.quotient c.correction e ok g char root
  simpa only [IntegerPolyRootReplay.eval,mul_zero,add_zero,Int.cast_one,mul_one] using h

variable {n : ℕ} {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}

theorem polynomial_gate {p : ℤ} {D out : ZP} (g : Q) (char : (p:Q)=0) (root : val D g=0)
    (x : Fin n→K) (v : Fin n→ZP) (h : ∀i,Presented f q (x i) (val (v i) g))
    (e : Term n) (c : Witness) (ok : c.check p D out (e.substitute v)=true) :
    Presented f q (e.value x) (val out g):=by
  have H:=e.paired h
  rw [←Term.at_residue,c.identifies ok g char root] at H
  exact H

theorem rational_gate {p : ℤ} {D out inv : ZP} (g : Q) (char : (p:Q)=0) (root : val D g=0)
    (x : Fin n→K) (v : Fin n→ZP) (h : ∀i,Presented f q (x i) (val (v i) g))
    (reflects : ∀a,IsUnit (q a)→f a≠0) (a b : Term n) (i c : Witness)
    (okInv : i.check p D [1] (.times (.atom inv) (b.substitute v))=true)
    (okCross : c.check p D [] (.minus (.times (.atom out) (b.substitute v)) (a.substitute v))=true) :
    Presented f q (a.value x/b.value x) (val out g):=by
  apply ratio reflects (a.paired h) (b.paired h) (inv:=val inv g)
  · have H:=i.identifies okInv g char root
    simpa only [Packing.read,Term.at_residue,IntegerPolyRootReplay.eval,mul_zero,add_zero,Int.cast_one] using H
  · have H:=c.identifies okCross g char root
    apply sub_eq_zero.mp
    simpa only [Packing.read,Term.at_residue,IntegerPolyRootReplay.eval] using H

end RKResearch.Certified.Graded.ScalarFibreReduction.Guarded
