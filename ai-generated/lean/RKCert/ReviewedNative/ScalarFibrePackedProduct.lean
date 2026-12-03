module

public import RKCert.ReviewedNative.PolynomialPackedReducedInverse
public import RKCert.ReviewedNative.ScalarFibreProjective

@[expose] public section

/-! A single explicit inverse certifies a whole list of reduced numerators,
as a unit in the entire quotient, not at one chosen residue root. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Packing.ProductUnit
open Polynomial
local notation "val" => RKResearch.Certified.IntegerPolyRootReplay.eval

def prodExpr : List ZP → Expr
  | [] => .atom [1]
  | f::fs => .times (.atom f) (prodExpr fs)

theorem prodExpr_read {S : Type*} [CommRing S] (g : S) (fs : List ZP) :
    read g (prodExpr fs) = (fs.map (fun f => val f g)).prod := by
  induction fs with
  | nil => simp [prodExpr,read,IntegerPolyRootReplay.eval]
  | cons f fs ih => simp only [prodExpr,read,List.map_cons,List.prod_cons,ih]

def check (p : ℤ) (D A B J : ZP) (fs : List ZP) (base : ℕ) : Bool :=
  equalCheck base (.plus (.times (.atom A) (.atom D)) (.times (.atom B) (prodExpr fs)))
    (.plus (.atom [1]) (.coeff p (.atom J)))

theorem at_root {S : Type*} [CommRing S] (p : ℤ) (D A B J : ZP) (fs : List ZP) {base : ℕ}
    (cert : check p D A B J fs base = true) (g : S) (char : (p:S)=0) (root : val D g=0) :
    IsUnit (fs.map (fun f => val f g)).prod := by
  have e := eq_of_packed g (show equalCheck _ _ _ = true from cert)
  change val A g * val D g + val B g * read g (prodExpr fs) = val [1] g + (p:S)*val J g at e
  rw [root,mul_zero,zero_add,prodExpr_read,char,zero_mul,add_zero] at e
  exact isUnit_iff_exists_inv'.mpr ⟨_,by simpa only [IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero] using e⟩

theorem on_entire_fibre {S : Type*} [CommRing S] (p : ℤ) (D A B J : ZP) (fs : List ZP) {base : ℕ}
    (cert : check p D A B J fs base = true) (char : (p:S)=0) :
    IsUnit (fs.map (fun f => val f (AdjoinRoot.root (val D (X:S[X]))))).prod := by
  let F := val D (X:S[X])
  have h : (p:AdjoinRoot F)=0 := by
    simpa only [map_intCast,map_zero] using congrArg (AdjoinRoot.of F) char
  apply at_root p D A B J fs cert _ h
  change val D ((AdjoinRoot.mk F) X)=0
  rw [← DenseUnit.hom_horner]
  exact AdjoinRoot.mk_self

end RKResearch.Certified.IntegerPolyRootReplay.Packing.ProductUnit
