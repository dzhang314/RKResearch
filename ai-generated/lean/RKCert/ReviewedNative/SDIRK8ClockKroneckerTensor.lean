module

public import RKCert.ReviewedNative.SDIRK8ClockKroneckerOriginal

@[expose] public section

/-! A tensor is listed by increasing power of the product and then of
the sum. Its innermost lists contain the integer diagonal coefficients. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker

local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

def powC (a : Circuit) : ℕ → Circuit
  | 0=>intC 1
  | n+1=>powC a n ⊠ a

def nestedC (a : Circuit) : List Circuit → Circuit
  | []=>.atom []
  | f::t=>f ⊞ a ⊠ nestedC a t

def horner {R : Type*} [CommRing R] (z : R) : List R → R
  | []=>0
  | a::t=>a+z*horner z t

def tensorC (a b : Circuit) (t : List (List ZP)) := nestedC b
  (t.map (fun p=>nestedC a (p.map Circuit.atom)))

def tensorValue {R : Type*} [CommRing R] (g a b : R) (t : List (List ZP)) :=
  horner b (t.map (fun p=>horner a (p.map (fun f=>eval f g))))

def guardC (k : ℤ) :=
  let g:=Circuit.atom [0,1]; let u:=intC k; let v:=Circuit.y
  powC g 4 ⊠ powC u 3 ⊠ powC (u ⊟ intC 1) 2 ⊠ (u ⊟ intC 2) ⊠
    powC v 3 ⊠ powC (v ⊟ intC 1) 2 ⊠ (v ⊟ intC 2)

def scaledC (k : ℤ) (t : List (List ZP)) :=
  intC 10070523904 ⊠ powC (guardC k) 3 ⊠
    tensorC (intC k ⊞ .y) (intC k ⊠ .y) t

theorem intC_value {R : Type*} [CommRing R] (g v : R) (k : ℤ) :
    value g v (intC k)=(k:R) := by simp [intC,value,eval]

theorem powC_value {R : Type*} [CommRing R] (g v : R) (p : Circuit) (n : ℕ) :
    value g v (powC p n)=(value g v p)^n := by
  induction n with
  | zero=>simp only [powC,intC_value,Int.cast_one,pow_zero]
  | succ n ih=>simp only [powC,value,ih,pow_succ]

theorem nestedC_value {R : Type*} [CommRing R] (g v : R) (a : Circuit) (p : List Circuit) :
    value g v (nestedC a p)=horner (value g v a) (p.map (value g v)) := by
  induction p with
  | nil=>rfl
  | cons f p ih=>simp only [nestedC,value,List.map_cons,horner,ih]

theorem tensorC_value {R : Type*} [CommRing R] (g v : R) (a b : Circuit) (t : List (List ZP)) :
    value g v (tensorC a b t)=tensorValue g (value g v a) (value g v b) t := by
  simp only [tensorC,tensorValue,nestedC_value,List.map_map,Function.comp_def,value]

def integralGuard {R : Type*} [CommRing R] (g u v : R) :=
  g^4*u^3*(u-1)^2*(u-2)*v^3*(v-1)^2*(v-2)

theorem integralGuard_field {R : Type*} [Field R] (g u v : R) :
    integralGuard g u v=ratioGuard g u v:=rfl

theorem guardC_value {R : Type*} [CommRing R] (g v : R) (k : ℤ) :
    value g v (guardC k)=integralGuard g (k:R) v := by
  simp only [guardC,integralGuard,powC_value,value,intC_value,eval,Int.cast_zero,Int.cast_one,
    Int.cast_ofNat,mul_zero,add_zero,mul_one,zero_add]

theorem scaledC_value {R : Type*} [CommRing R] (g v : R) (k : ℤ) (t : List (List ZP)) :
    value g v (scaledC k t)=10070523904*(integralGuard g (k:R) v)^3*
      tensorValue g ((k:R)+v) ((k:R)*v) t := by
  simp only [scaledC,value,intC_value,Int.cast_ofNat,powC_value,guardC_value,tensorC_value]

end RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
