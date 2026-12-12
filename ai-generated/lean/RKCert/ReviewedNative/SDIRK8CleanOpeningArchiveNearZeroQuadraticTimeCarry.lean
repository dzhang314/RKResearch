module

public import RKCert.ReviewedNative.IntegerPackedExprEquality
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

@[expose] public section

/-! A short characteristic-zero product check: four integer time
tapes in the radical basis 1,z,z²,z³. The time variable and the
radical stay independent. At most seven leaf products enter one
packed read. No time convolution is reduced in the proof. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay
open IntegerPolyRootReplay.Packing (Expr equalCheck eq_of_packed)

abbrev QuadraticTimeTapes := Fin 4→ZP

def quadraticTapeRead {R : Type*} [CommRing R] (t z : R) (p : QuadraticTimeTapes) : R :=
  IntegerPolyRootReplay.eval (p 0) t+IntegerPolyRootReplay.eval (p 1) t*z+
    IntegerPolyRootReplay.eval (p 2) t*z^2+IntegerPolyRootReplay.eval (p 3) t*z^3

def quadraticTapeLeafProduct (p q : QuadraticTimeTapes) (i j : Fin 4) : Expr :=
  .times (.atom (p i)) (.atom (q j))

def quadraticRawTapeProduct (p q : QuadraticTimeTapes) : Fin 7→Expr :=
  let c:=quadraticTapeLeafProduct p q
  ![c 0 0,.plus (c 0 1) (c 1 0),.plus (.plus (c 0 2) (c 1 1)) (c 2 0),
    .plus (.plus (.plus (c 0 3) (c 1 2)) (c 2 1)) (c 3 0),
    .plus (.plus (c 1 3) (c 2 2)) (c 3 1),.plus (c 2 3) (c 3 2),c 3 3]

def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=
  let c:=quadraticRawTapeProduct p q
  ![.minus (.minus (c 0) (c 4)) (.coeff 10 (c 6)),.minus (c 1) (c 5),
    .plus (.plus (c 2) (.coeff 10 (c 4))) (.coeff 99 (c 6)),.plus (c 3) (.coeff 10 (c 5))]

def quadraticTapeCarryCheck (base width : ℕ) (p q remainder carry : QuadraticTimeTapes)
    (i : Fin 4) : Bool :=
  equalCheck base (quadraticTapeProductExpr p q i)
    (.plus (.atom (remainder i)) (.times (.atom (IntegerPolyRootReplay.shift [1] width)) (.atom (carry i))))

private theorem val_hom {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (x : R) (p : ZP) :
    f (IntegerPolyRootReplay.eval p x)=IntegerPolyRootReplay.eval p (f x) := by
  induction p with
  | nil => exact map_zero f
  | cons a p ih => simp only [IntegerPolyRootReplay.eval,map_add,map_mul,map_intCast,ih]

theorem quadratic_tape_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (t z : R) (p : QuadraticTimeTapes) :
    f (quadraticTapeRead t z p)=quadraticTapeRead (f t) (f z) p := by
  simp only [quadraticTapeRead,map_add,map_mul,map_pow,val_hom]

private theorem reduced_product_read {R : Type*} [CommRing R]
    (t z : R) (rel : z^4=10*z^2-1) (p q : QuadraticTimeTapes) :
    quadraticTapeRead t z p*quadraticTapeRead t z q=
      Packing.read t (quadraticTapeProductExpr p q 0)+
      Packing.read t (quadraticTapeProductExpr p q 1)*z+
      Packing.read t (quadraticTapeProductExpr p q 2)*z^2+
      Packing.read t (quadraticTapeProductExpr p q 3)*z^3 := by
  have h5 : z^5=10*z^3-z := by
    calc
      z^5=z^4*z := pow_succ _ _
      _=_ := by rw [rel]; ring
  have h6 : z^6=99*z^2-10 := by
    calc
      z^6=z^5*z := pow_succ _ _
      _=10*z^4-z^2 := by rw [h5]; ring
      _=_ := by rw [rel]; ring
  let C:=fun j=>Packing.read t (quadraticRawTapeProduct p q j)
  have raw : quadraticTapeRead t z p*quadraticTapeRead t z q=
      C 0+C 1*z+C 2*z^2+C 3*z^3+C 4*z^4+C 5*z^5+C 6*z^6 := by
    simp [quadraticTapeRead,C,quadraticRawTapeProduct,quadraticTapeLeafProduct,Packing.read]
    ring
  rw [raw,rel,h5,h6]
  change C 0+C 1*z+C 2*z^2+C 3*z^3+C 4*(10*z^2-1)+C 5*(10*z^3-z)+C 6*(99*z^2-10)=
    (C 0-C 4-((10:ℤ):R)*C 6)+(C 1-C 5)*z+(C 2+((10:ℤ):R)*C 4+((99:ℤ):R)*C 6)*z^2+(C 3+((10:ℤ):R)*C 5)*z^3
  simp only [Int.cast_ofNat]
  ring

/-- The integer equalities and bounds are checked independently,
with no identification of the radical z and the nilpotent time. -/
theorem quadratic_tape_mul_of_carry {R : Type*} [CommRing R]
    (t z : R) (base width : ℕ) (p q remainder carry : QuadraticTimeTapes)
    (relation : z^4=10*z^2-1) (nil : t^width=0)
    (check : ∀ i : Fin 4, quadraticTapeCarryCheck base width p q remainder carry i=true) :
    quadraticTapeRead t z p*quadraticTapeRead t z q=quadraticTapeRead t z remainder := by
  have mono : IntegerPolyRootReplay.eval (IntegerPolyRootReplay.shift [1] width) t=t^width := by
    rw [IntegerPolyRootReplay.eval_shift]
    simp [IntegerPolyRootReplay.eval]
  have pay (i : Fin 4) :
      Packing.read t (quadraticTapeProductExpr p q i)=IntegerPolyRootReplay.eval (remainder i) t := by
    let tail : Expr := .plus (.atom (remainder i))
      (.times (.atom (IntegerPolyRootReplay.shift [1] width)) (.atom (carry i)))
    have h : equalCheck base (quadraticTapeProductExpr p q i) tail=true := check i
    have e := eq_of_packed t h
    simpa only [tail,Packing.read,mono,nil,zero_mul,add_zero] using e
  rw [reduced_product_read t z relation p q,pay 0,pay 1,pay 2,pay 3]
  rfl

theorem quadratic_tape_scaled_mul_of_carry {R : Type*} [CommRing R]
    (t z d e A B : R) (base width : ℕ) (p q remainder carry : QuadraticTimeTapes)
    (relation : z^4=10*z^2-1) (nil : t^width=0)
    (leftFit : quadraticTapeRead t z p=d*A) (rightFit : quadraticTapeRead t z q=e*B)
    (check : ∀ i : Fin 4, quadraticTapeCarryCheck base width p q remainder carry i=true) :
    (d*e)*(A*B)=quadraticTapeRead t z remainder := by
  calc
    _=quadraticTapeRead t z p*quadraticTapeRead t z q := by rw [leftFit,rightFit]; ring
    _=_ := quadratic_tape_mul_of_carry t z base width p q remainder carry relation nil check

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
