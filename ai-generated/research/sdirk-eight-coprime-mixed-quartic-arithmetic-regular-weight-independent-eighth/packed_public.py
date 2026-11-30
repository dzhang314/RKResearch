"""Bit-sliced no-carry certificate: exact same polynomial Bezout arrays, only grouped in 32-lane hex blocks to limit stock compiler memory."""
from pathlib import Path
def emit(TR):
 s="""module

public import Init

/-! The genuine arithmetic-head quiet-eighth homogeneous projection. 80-bit coefficient lanes, 32 lanes per syntactic constant. -/
public section
namespace RKCert.Portable.SDIRK8ArithmeticFiniteWeightIndependentEighth
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000
def radix : Nat := 1 <<< 80
def unpackBlocks (a : List Nat) : Nat := a.foldr (fun x y => x + (y <<< 2560)) 0
def laneShift (n : Nat) : Nat := (List.replicate (n / 128) ()).foldl (fun a _ => a <<< 10240) (1 <<< (80*(n%128)))
def laneMask (n bits : Nat) : Nat := ((laneShift n - 1) / (radix-1)) * ((1 <<< bits)-1)
def bounded (n bits x : Nat) : Bool := (x &&& laneMask n bits) == x
def gate (p : Nat) (f h u v a : Nat) : Bool :=
  decide (p<2^30 ∧ laneShift 3068≤f) &&
  [f,h,u,v].all (bounded 3069 30) && bounded 6137 44 a &&
  decide (6140*(2^30-1)^2<radix ∧ 1+p*(2^44-1)<radix) &&
  f*u+h*v == 1+p*a
"""
 for p,row in sorted(TR.items()):
  key='main' if p==998244353 else 'control'
  assert len(row[0])==3069
  for lab,arr in zip('fhuva',row):
   bits=44 if lab=='a' else 30;assert all(0<=x<2**bits for x in arr)
   assert len(arr)<= (6137 if lab=='a' else 3069)
   blocks=[sum(x<<(80*j) for j,x in enumerate(arr[k:k+32])) for k in range(0,len(arr),32)]
   assert all((blocks[k//32]>>(80*(k%32)))%2**80==x for k,x in enumerate(arr))
   s+='def '+key+lab+' : Nat := unpackBlocks ['+', '.join(hex(a) for a in blocks)+']\n'
  s+='theorem '+key+'FourthUnit : gate '+str(p)+' '+' '.join(key+j for j in 'fhuva')+' = true := by decide\n'
 s+='theorem fourthCap : 364 + min (3480 - 3432) (min (2886 - 2862) (2886 - 2862)) = 388 := by decide\nend RKCert.Portable.SDIRK8ArithmeticFiniteWeightIndependentEighth\nend\n'
 return s
