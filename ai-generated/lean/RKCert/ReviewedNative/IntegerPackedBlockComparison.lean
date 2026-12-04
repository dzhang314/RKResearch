module

public import RKCert.ReviewedNative.IntegerChunkedBezout

@[expose] public section
namespace RKResearch.Certified.IntegerPolyRootReplay.Chunked
open Packing

def eqCheck (B : ℕ) (p : Expr) (blocks : List ZP) :=
  decide (Packing.read (B:ℤ) p=readBlocks (B:ℤ) blocks) && decide (bound p+weight blocks<B)

theorem equality {R : Type*} [CommRing R] (x : R) {B : ℕ} {p : Expr} {blocks : List ZP}
    (h : eqCheck B p blocks=true) : Packing.read x p=eval blocks.flatten x := by
  have b:=Bool.and_eq_true_iff.mp h
  apply eq_of_packed x (q:=.atom blocks.flatten)
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true (by simpa only [Packing.read,values] using of_decide_eq_true b.1),
    decide_eq_true (by simpa only [bound,weights] using of_decide_eq_true b.2)⟩

end RKResearch.Certified.IntegerPolyRootReplay.Chunked
