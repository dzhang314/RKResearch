module

public import HeadNumData

@[expose] public section

namespace ERK11HeadNumerators
open ERKEndpoint
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def add : P→P→P
  | [],b=>b
  | a,[]=>a
  | a::as,b::bs=>(a+b)::add as bs

def scale (a : Int) : P→P
  | []=>[]
  | b::bs=>(a*b)::scale a bs
def sub (p q : P) : P := add p (scale (-1) q)
def mul : P→P→P
  | [],_=>[]
  | a::as,b=>add (scale a b) (0::mul as b)
def power (p : P) : Nat→P
  | 0=>[1]
  | n+1=>mul p (power p n)

def eval (w : Int) : P→Int
  | []=>0
  | c::cs=>c+w*eval w cs

def trim : P→P
  | []=>[]
  | a::as=>
    let b:=trim as
    if a=0 ∧ b=[] then [] else a::b

def eqp (p q : P) : Bool := decide (trim p=trim q)
def sum : Nat→(Nat→P)→P
  | 0,_=>[]
  | n+1,f=>add (sum n f) (f n)

def inTap (i j : Nat) : P := (Adata[i]!)[j]!
def decTap (k i : Nat) : P := (Bdata[k]!)[i]!

def profileNum : Tree→Nat→P
  | .leaf,_=>[1]
  | .graft a b,i=>
    mul (profileNum a i) (scale b.order (sum i (fun j=>mul (inTap i j) (profileNum b j))))

def Eerror (t : Tree) : P :=
  sub (add (scale 2 (profileNum t 3)) (profileNum t 4))
    (scale 3 (power (scale 2 dA) (t.order-1)))

def lastErr (t : Tree) : P :=
  sub (profileNum t 6) (power (mul [0,1] dA) (t.order-1))

def Lw : P := sum 6 (fun k=>mul (Ldata[k]!) (power [0,1] k))

def nonUnary (t : Tree) : Bool :=
  match t with
  | .leaf=>true
  | .graft .leaf _=>false
  | .graft (.graft ..) _=>true

def gateE (t : Tree) : Bool :=
  if t.order≤5 ∨ nonUnary t then eqp (Eerror t) [] else true

def gateLast (t : Tree) : Bool :=
  if t.order=6 then eqp (scale 48 (lastErr t)) (mul Lw (Eerror t)) else eqp (lastErr t) []

def gateDecoder (k : Nat) (t : Tree) : Bool :=
  let n:=t.order
  let read:=sum 7 (fun i=>mul (decTap k i) (profileNum t i))
  let nominal:=if k=n then scale 240 (mul dB (power dA n)) else []
  let defect:=if n=5 then scale n (mul (mul dB (Ldata[k]!)) (Eerror (.graft .leaf t))) else []
  eqp (scale (240*n) (mul dA read)) (add nominal defect)

theorem e_guard_all : (Tree.through 6).all gateE=true := by decide +kernel
theorem seventh_guard_all : (Tree.through 6).all gateLast=true := by decide +kernel
#print axioms e_guard_all
#print axioms seventh_guard_all

theorem coeff_guard_0 : (Tree.through 5).all (gateDecoder 0)=true := by decide +kernel
#print axioms coeff_guard_0
theorem coeff_guard_1 : (Tree.through 5).all (gateDecoder 1)=true := by decide +kernel
#print axioms coeff_guard_1
theorem coeff_guard_2 : (Tree.through 5).all (gateDecoder 2)=true := by decide +kernel
#print axioms coeff_guard_2
theorem coeff_guard_3 : (Tree.through 5).all (gateDecoder 3)=true := by decide +kernel
#print axioms coeff_guard_3
theorem coeff_guard_4 : (Tree.through 5).all (gateDecoder 4)=true := by decide +kernel
#print axioms coeff_guard_4
theorem coeff_guard_5 : (Tree.through 5).all (gateDecoder 5)=true := by decide +kernel
#print axioms coeff_guard_5

end ERK11HeadNumerators
