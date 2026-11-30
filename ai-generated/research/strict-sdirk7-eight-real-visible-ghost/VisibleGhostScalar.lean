
module

public import Init.Grind

@[expose] public section

namespace SDIRK7VisibleGhost
open Lean.Grind

/-- Clearing actual column six with visible quadratic defect.
Indices are the original one-based physical row/column indices. -/
theorem rearGhostColumn {K : Type} [CommRing K]
    (x6 x7 x8 b7 b8 e76 e86 e87 : K)
    (adj6 : b7*e76+b8*e86=0) (adj7 : b8*e87=(x8-x7)*b7)
    (g6 : b7*((x7-x6-2)*e76)+b8*((x8-x6-2)*e86-e87*e76)=0) :
    (2*(x8-x7)*b7)*e76=0 := by
  have h :
      b7*((x7-x6-2)*e76)+b8*((x8-x6-2)*e86-e87*e76)=
      (x8-x6-2)*(b7*e76+b8*e86)+((x7-x8)*b7-b8*e87)*e76 := by
    grind
  have e :
      (x8-x6-2)*(b7*e76+b8*e86)+((x7-x8)*b7-b8*e87)*e76=
      -(2*(x8-x7)*b7)*e76 := by
    rw [adj6,adj7]
    grind
  rw [g6,e] at h
  grind

structure Case where
  p : Nat
  d : Nat
  a : List (List Nat)
  b : List (List Nat)
  ap : List (List Nat)
  bp : List (List Nat)

def qZero (d : Nat) : List Nat := List.replicate d 0
def qOne (d : Nat) : List Nat := 1::List.replicate (d-1) 0
def qadd (p : Nat) (a b : List Nat) : List Nat :=
  List.zipWith (fun x y => (x+y)%p) a b

def reduceV (e i : Nat) : Nat :=
  if e=2 then if i=0 then 1 else 2 else if e=i then 1 else 0
def reduceU (p e i : Nat) : Nat :=
  let h := (p+1)/2
  let q := (h*h)%p
  if e=3 then ([p-h,p-(3*q)%p,3] : List Nat)[i]!
  else if e=4 then ([p-(3*h)%p,p-(11*q)%p,(33*q)%p] : List Nat)[i]!
  else if e=i then 1 else 0

/-- Basis [1,v,u,uv,u²,u²v]. Dimension two uses its first two elements.
The monic reductions are v²=2v+1 and u³=3u²−3u/4−1/2. -/
def qmul (p d : Nat) (a b : List Nat) : List Nat :=
  (List.range d).map (fun r=>
    ((List.range d).foldl (fun c i=>
      (List.range d).foldl (fun e j=>
        let cv := reduceV (i%2+j%2) (r%2)
        let cu := reduceU p (i/2+j/2) (r/2)
        e+a[i]!*b[j]!*cv*cu)
      c) 0)%p)

def coeff (d : Nat) (a : List (List Nat)) (i : Nat) : List Nat :=
  (a[i]?).getD (qZero d)
def conv (p d : Nat) (a b : List (List Nat)) (k : Nat) : List Nat :=
  (List.range (k+1)).foldl (fun c i=>
    qadd p c (qmul p d (coeff d a i) (coeff d b (k-i)))) (qZero d)

def qok (p d : Nat) (a : List Nat) : Bool :=
  (a.length == d) && a.all (fun x=>decide (x < p))
def qIrreducible (p d : Nat) : Bool :=
  ((p==11)||(p==13)||(p==19)) && ((d==2)||(d==6)) &&
  (List.range p).all (fun x=>decide ((x*x+(2*p-2*x)+(p-1))%p ≠ 0)) &&
  (d==2 || (List.range p).all (fun x=>
    decide ((4*x*x*x+(12*p*p-12*x*x)+3*x+2)%p ≠ 0)))

def check (C : Case) : Bool :=
  qIrreducible C.p C.d &&
  [C.a,C.b,C.ap,C.bp].all (fun xs=>xs.all (qok C.p C.d)) &&
  !(C.a.getLastD (qZero C.d) == qZero C.d) &&
  !(C.b.getLastD (qZero C.d) == qZero C.d) &&
  (List.range (1+max (C.a.length+C.ap.length) (C.b.length+C.bp.length))).all (fun k=>
    qadd C.p
      (conv C.p C.d C.a C.ap k)
      (conv C.p C.d C.b C.bp k) ==
    (if k==0 then qOne C.d else qZero C.d))

#print axioms rearGhostColumn
end SDIRK7VisibleGhost

