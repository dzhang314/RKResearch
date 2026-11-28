module

public import RKCert.ReviewedNative.CubicQuadraticQuadraticCore
public import Init.Omega

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerFlagReplay
open CubicQuadraticQuadraticReplay

abbrev V := Fin 15 → C12

structure Packet where
  red : Reductions
  ad : Nat
  bd : Nat
  cd : Nat
  a : Nat → Nat → C12
  b : Nat → C12
  clock : Nat → C12
  size : Nat → Nat
  gd : Nat → Nat
  basis : Nat → Nat → Nat → C12
  badInverse : C12
  badInvDen : Nat

def aDen (P : Packet) := P.ad+1
def bDen (P : Packet) := P.bd+1
def cDen (P : Packet) := P.cd+1
def gDen (P : Packet) (d : Nat) := P.gd d+1
def invDen (P : Packet) := P.badInvDen+1

def csum : {n : Nat} → (Fin n → C12) → C12
  | 0, _ => pack 0
  | n+1, f => add (f 0) (csum (fun j : Fin n => f j.succ))

def power (D : Reductions) (x : C12) : Nat → C12
  | 0 => pack 1
  | n+1 => smul D (power D x n) x

def rawA (P : Packet) (i j : Fin 15) : C12 :=
  if j < i then P.a i.val j.val else pack 0
def rawB (P : Packet) : V := fun i => P.b i.val
def node (P : Packet) : V := fun i => P.clock i.val
def one : V := fun _ => pack 1
def powC (P : Packet) (j : Nat) : V := fun i => power P.red (node P i) j
def gen (P : Packet) (d : Nat) (i : Fin (P.size d)) : V := fun j => P.basis d i.val j.val

def subV (u v : V) : V := fun i => add (u i) (sc (-1) (v i))
def mulV (P : Packet) (u v : V) : V := fun i => smul P.red (u i) (v i)
def scale (n : Nat) (u : V) : V := fun i => sc (Int.ofNat n) (u i)
def act (P : Packet) (v : V) : V :=
  fun i => csum fun j => smul P.red (rawA P i j) (v j)
def out (P : Packet) (v : V) : C12 :=
  csum fun j => smul P.red (rawB P j) (v j)

def pivot (j : Nat) : Fin 15 := ⟨(j+1)%15,Nat.mod_lt _ (by decide)⟩
def combo (P : Packet) (d : Nat) (v : V) : V :=
  fun i => csum fun j : Fin (P.size d) => smul P.red (v (pivot j.val)) (gen P d j i)

def eqV (v w : V) : Bool :=
  (List.finRange 15).all fun i => decide (v i = w i)
def checkMember (P : Packet) (d : Nat) (v : V) : Bool :=
  eqV (scale (gDen P d) v) (combo P d v)
def checkNode (P : Packet) : Bool :=
  eqV (scale (cDen P) (act P one)) (scale (aDen P) (node P))
def checkA (P : Packet) (d : Nat) (i : Fin (P.size d)) : Bool :=
  checkMember P (d+1) (act P (gen P d i))
def checkC (P : Packet) (d : Nat) (i : Fin (P.size d)) : Bool :=
  checkMember P (d+1) (mulV P (node P) (gen P d i))
def checkProduct (P : Packet) (d e : Nat) (i : Fin (P.size d)) (j : Fin (P.size e)) : Bool :=
  checkMember P (d+e) (mulV P (gen P d i) (gen P e j))
def primitive (P : Packet) (d : Nat) : V :=
  subV (scale ((d+1)*cDen P) (act P (powC P d))) (scale (aDen P) (powC P (d+1)))
def checkPrimitive (P : Packet) (d : Nat) : Bool := checkMember P (d+1) (primitive P d)
def checkSilent (P : Packet) (d : Nat) (i : Fin (P.size d)) : Bool :=
  decide (out P (gen P d i) = pack 0)
def checkScalar (P : Packet) (d : Nat) : Bool :=
  decide (sc (Int.ofNat (d+1)) (out P (powC P d)) =
    pack (Int.ofNat (bDen P*cDen P^d)))
def bushNumerator (P : Packet) : C12 :=
  add (sc 11 (out P (powC P 10))) (pack (-Int.ofNat (bDen P*cDen P^10)))
def checkBush (P : Packet) : Bool :=
  decide (smul P.red (bushNumerator P) P.badInverse =
    pack (Int.ofNat (bDen P*cDen P^10*invDen P)))

structure Receipts (P : Packet) : Prop where
  node : checkNode P = true
  stepA : ∀ d < 9, ∀ i, checkA P d i = true
  stepC : ∀ d < 9, ∀ i, checkC P d i = true
  product : ∀ d e, d+e < 10 → ∀ i j, checkProduct P d e i j = true
  primitive : ∀ d < 9, checkPrimitive P d = true
  silent : ∀ d < 10, ∀ i, checkSilent P d i = true
  scalar : ∀ d < 10, checkScalar P d = true
  bush : checkBush P = true

end RKResearch.Certified.ERK10Q3TowerFlagReplay
