module

public import RKCert.ReviewedNative.FiveSiteSquareHomogeneous
public import RKCert.ReviewedNative.IntegerPackedQuotientDecode

@[expose] public section
namespace RKResearch.Certified.FiveSiteCardinal.Circuit
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Expr.plus
local infixl:65 " ⊟ " => Expr.minus
local infixl:70 " ⊠ " => Expr.times

def fourth (a b c d : Expr) (M : ℕ→Expr) : Expr :=
  (a⊠b⊠c⊠d)⊠M 0 ⊟ (a⊠b⊠c⊞a⊠b⊠d⊞a⊠c⊠d⊞b⊠c⊠d)⊠M 1 ⊞
  (a⊠b⊞a⊠c⊞a⊠d⊞b⊠c⊞b⊠d⊞c⊠d)⊠M 2 ⊟ (a⊞b⊞c⊞d)⊠M 3 ⊞ M 4
def cardE (c : Fin 5→ZP) (i : Fin 5) : Expr :=
  let z:=Expr.atom (c i)
  (z⊟.atom (c (i+1)))⊠(z⊟.atom (c (i+2)))⊠(z⊟.atom (c (i+3)))⊠(z⊟.atom (c (i+4)))
def massE (c : Fin 5→ZP) (M : ℕ→ZP) (i : Fin 5) : Expr :=
  fourth (.atom (c (i+1))) (.atom (c (i+2))) (.atom (c (i+3))) (.atom (c (i+4))) (fun k=>.atom (M k))
def lineE (c V : Fin 5→ZP) (p q : ZP) (i : Fin 5) : Expr :=
  ((.atom (c 1)⊟.atom (c i))⊠.atom (V 0)⊠.atom p)⊞
  ((.atom (c i)⊟.atom (c 0))⊠.atom (V 1)⊠.atom q)
def prodE (v w : Fin 5→ZP) (i : Fin 5) : Expr := .atom (v i) ⊠ .atom (w i)
def sector (v w : Fin 5→ZP) (i : Fin 5) : Expr :=
  (.atom (v i)⊠.atom (v i))⊠
  (.atom (w (i+1))⊠.atom (w (i+2))⊠.atom (w (i+3))⊠.atom (w (i+4)))
def totalE (v w : Fin 5→ZP) := sector v w 0⊞sector v w 1⊞sector v w 2⊞sector v w 3⊞sector v w 4

variable {R : Type*} [CommRing R] (g : R)

theorem cardE_read (c : Fin 5→ZP) (i : Fin 5) :
    Packing.read g (cardE c i)=corner (fun j=>eval (c j) g) i (eval (c i) g) := rfl
theorem massE_read (c : Fin 5→ZP) (M : ℕ→ZP) (i : Fin 5) :
    Packing.read g (massE c M i)=readCorner (fun j=>eval (c j) g) i (fun k=>eval (M k) g) := rfl
theorem lineE_read (c V : Fin 5→ZP) (p q : ZP) (i : Fin 5) :
    Packing.read g (lineE c V p q i)=
      lineRead (fun j=>eval (c j) g) (fun j=>eval (V j) g) (eval p g) (eval q g) i := rfl
theorem prodE_read (v w : Fin 5→ZP) (i : Fin 5) :
    Packing.read g (prodE v w i)=eval (v i) g*eval (w i) g := rfl
theorem totalE_read (v w : Fin 5→ZP) :
    Packing.read g (totalE v w)=contracted (fun j=>eval (v j) g) (fun j=>eval (w j) g) := by
  simp only [totalE,sector,Packing.read,contracted,otherProduct,pow_two,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

theorem checked_read {B n : ℕ} {p q : ZP} {e : Expr} {c : ℤ} (root : eval p g=0)
    (h : decodedCheck B n (.minus e (.coeff c (.atom q))) p=true) :
    Packing.read g e=(c:R)*eval q g :=
  sub_eq_zero.mp (read_eq_zero_of_decoded g root h)

end RKResearch.Certified.FiveSiteCardinal.Circuit
