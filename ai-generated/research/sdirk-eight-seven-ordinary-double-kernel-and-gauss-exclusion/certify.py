"""All fixed rational polynomial identities for the seven-site ordinary double discrepancy."""
from fractions import Fraction as F
from functools import reduce
from pathlib import Path
import os,math
ROOT=Path(__file__).resolve().parent;NAME='SDIRK8SevenOrdinaryDoubleKernel'
def trim(a):
 while a and not a[-1]:a.pop()
 return a
def plus(a,b):return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def times(a,b):
 c=[0]*(len(a)+len(b))
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return trim(c)
def quo(a,b):
 c=[];a=a[:]
 while len(a)>=len(b):
  t=[0]*(len(a)-len(b))+[F(a[-1],b[-1])];c=plus(c,t);a=plus(a,times(t,[-k for k in b]))
 return c,a
def inv(a,b):
 if not b:return [F(1,a[-1])],[]
 q,r=quo(a,b);u,v=inv(b,r);return v,plus(u,times([-k for k in q],v))
def emit(p,t):
 if os.environ.get('RK8_EMIT')=='1':p.write_text(t)
 else:assert p.read_text()==t
def main():
 le=[([1],1),([-1,2],2),([1,-6,6],6),([-1,12,-30,20],20),([1,-20,90,-140,70],70)];K=[[sum((F(w*x[i]*x[j],k*k) for (x,k),w in zip(le,(1,12,180,2800)) if i<len(x) and j<len(x)),F(0)) for j in range(4)] for i in range(4)];assert all(y.denominator==1 for r in K for y in r);K=[[int(x) for x in r] for r in K];l3,l4=le[3][0],le[4][0]
 get=lambda a,k:a[k] if 0<=k<len(a) else 0
 for i in range(5):
  for j in range(5):
   left=(K[i-1][j] if i and j<4 else 0)-(K[i][j-1] if j and i<4 else 0);right=2*(get(l4,i)*get(l3,j)-get(l3,i)*get(l4,j));assert left==right
 for i in range(4):
  for j in range(4):assert sum(F(K[k][j],i+k+1) for k in range(4))==int(i==j)
 assert [sum(F(x,j+k+1) for k,x in enumerate(l3))/20 for j in range(4)]==[0,0,0,F(1,2800)]
 assert [sum(F(x,j+k+1) for k,x in enumerate(l4))/70 for j in range(5)]==[0,0,0,0,F(1,44100)]
 a,b=inv(l3,l4);m=math.lcm(*(x.denominator for x in a+b));ia,ib=[int(m*x) for x in a],[int(m*x) for x in b];assert plus(times(l3,ia),times(l4,ib))==[m]
 print('K3 coefficient matrix',K);print('original 20L3 and 70L4',l3,l4,'Bezout multipliers and positive unit',ia,ib,m);print('all 25 Christoffel-Darboux coefficients, 16 reproducing moments and nine Legendre moments verified')
 t="""module

public import Init

/-! Coefficients for the seven-site true double discrepancy, inverse Hilbert kernel and non-Gauss obstruction. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8SevenOrdinaryDoubleKernel
def coeff (p : List Int) (i : Nat) : Int := p[i]?.getD 0
def kern : List (List Int) := """+str(K)+"""
def lk (i j : Nat) : Int := coeff (kern[i]?.getD []) j
def l3 : List Int := """+str(l3)+"""
def l4 : List Int := """+str(l4)+"""
def a3 : List Int := """+str(ia)+"""
def a4 : List Int := """+str(ib)+"""
def moment (p : List Int) (j m : Nat) : Int :=
  ((List.range p.length).map (fun k => (m / (j+k+1) : Nat) * coeff p k)).sum
def christoffel : Bool := (List.range 5).all (fun i => (List.range 5).all (fun j =>
  (if i=0 then 0 else lk (i-1) j) - (if j=0 then 0 else lk i (j-1)) ==
    2*(coeff l4 i * coeff l3 j-coeff l3 i * coeff l4 j)))
def hilbert : Bool := (List.range 4).all (fun i => (List.range 4).all (fun j =>
  ((List.range 4).map (fun k => (420 / (i+k+1) : Nat) * lk k j)).sum == (if i=j then 420 else 0)))
def conv (p q : List Int) (i : Nat) : Int := ((List.range (i+1)).map (fun k => coeff p k * coeff q (i-k))).sum
def bezout : Bool := (List.range 7).all (fun i =>
  conv l3 a3 i + conv l4 a4 i == (if i=0 then """+str(m)+""" else 0))
theorem christoffelDarboux : christoffel = true := by decide
theorem inverseHilbert : hilbert = true := by decide
theorem consecutiveCoprime : bezout = true := by decide
theorem cubicMoments : (List.range 4).map (fun j => moment l3 j 420) = [0,0,0,3] := by decide
theorem quarticMoments : (List.range 5).map (fun j => moment l4 j 2520) = [0,0,0,0,4] := by decide
end RKCert.Portable.SDIRK8SevenOrdinaryDoubleKernel
end
"""
 emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
if __name__=='__main__':main()
