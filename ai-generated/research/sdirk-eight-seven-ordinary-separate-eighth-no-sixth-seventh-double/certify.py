"""Original characteristic-zero cofactor and monic-division arithmetic on the multiplicity-safe shared middle stage."""
from fractions import Fraction as Q
from pathlib import Path
import os
ROOT=Path(__file__).resolve().parent;NAME='SDIRK8SevenOrdinaryNoSoleMiddleDouble'
def add(a,b):return [((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)) for i in range(max(len(a),len(b)))]
def sub(a,b):return add(a,[-x for x in b])
def mul(a,b):
 z=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):z[i+j]+=x*y
 return z
def W(a):return [sum(Q(a[j],j-k) for j in range(k+1,len(a))) for k in range(len(a)-1)]
def main():
 l3=[-1,12,-30,20];l4=[1,-20,90,-140,70];rows=[]
 for n in range(9):
  f=[0]*n+[1];a=sub(mul(f,W(l4)),mul(l4,W(f)));a=[840*x for x in a]+[0]*4;assert all(x.denominator==1 for x in a) and not any(a[4:]);rows.append(list(map(int,a[:4])))
  if n<8:q=sub(W([0]+f),[0]+W(f));assert q[0]==Q(1,n+1) and not any(q[1:])
 b=sub(mul(l3,W(l4)),mul(l4,W(l3)));assert b[0]==Q(1,2) and not any(b[1:]);print('840*70 bracket coefficients on degrees zero through eight',rows);print('weighted adjacent constant 420; eight exact monic shift divided differences confirmed')
 t='''module

public import Init

/-! Finite coefficient lemmas for the double-node Cauchy cofactor; sources are not a universal formal RK theorem. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8SevenOrdinaryNoSoleMiddleDouble
def l3 : List Int := [-1,12,-30,20]
def l4 : List Int := [1,-20,90,-140,70]
def table : List (List Int) := '''+str(rows)+'''
def cf (p : List Int) (k : Nat) : Int := p[k]?.getD 0
def wMono (n k : Nat) : Int := if k<n then (840 / (n-k) : Nat) else 0
def w (p : List Int) (k : Nat) : Int := ((List.range p.length).map (fun j => cf p j * wMono j k)).sum
def fxw (p : List Int) (n k : Nat) : Int :=
 ((List.range (k+1)).map (fun j => cf p j * wMono n (k-j))).sum
def bracket (n k : Nat) : Int := (if n≤k then w l4 (k-n) else 0)-fxw l4 n k
def polyw (p q : List Int) (k : Nat) : Int :=
 ((List.range (k+1)).map (fun i => cf p i * w q (k-i))).sum
theorem cofactorOnAllMonomials : (List.range 9).all (fun n => (List.range 12).all (fun k =>
 bracket n k == cf (table[n]?.getD []) k)) = true := by decide
theorem adjacentConstant : (List.range 8).all (fun k =>
 polyw l3 l4 k - polyw l4 l3 k == (if k=0 then 420 else 0)) = true := by decide
theorem degreeSevenShift : (List.range 8).all (fun n => (List.range 9).all (fun k =>
 wMono (n+1) k - (if k=0 then 0 else wMono n (k-1)) == (if k=0 then (840 / (n+1) : Nat) else 0))) = true := by decide
end RKCert.Portable.SDIRK8SevenOrdinaryNoSoleMiddleDouble
end
''';f=ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean')
 if os.environ.get('RK8_EMIT')=='1':f.write_text(t)
 else:assert f.read_text()==t
if __name__=='__main__':main()
