"""Exact coprimality over the complete original degree-eight diagonal field."""
from flint import fmpq_poly as P
from math import comb
from pathlib import Path
from hashlib import sha256
q=P([0,1]);D=P([9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]);T=7*q+2
def r(x):return x%D
def inv(x):
 a,b,_=x.xgcd(D);assert a==P([1]);u=r(b);assert r(u*x)==P([1]);return u
def at(cs,x):return r(sum((v*x**j for j,v in enumerate(cs)),P([])))
def scale(cs,z):return [r(v*z)for v in cs]
def div(a,b):
 a=a[:];quot=[P([])]*max(0,len(a)-len(b)+1);ib=inv(b[-1])
 while len(a)>=len(b):
  k=len(a)-len(b);v=r(a[-1]*ib);quot[k]=v
  for i,c in enumerate(b):a[k+i]=r(a[k+i]-v*c)
  while a and a[-1].is_zero():a.pop()
 return quot,a
def mul(a,b):
 u=[P([])]*max(0,len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):u[i+j]=r(u[i+j]+x*y)
 return u
def su(a,b,minus=False):
 v=[r((a[i]if i<len(a)else P([]))+(-1 if minus else 1)*(b[i]if i<len(b)else P([])))for i in range(max(len(a),len(b)))]
 while v and v[-1].is_zero():v.pop()
 return v
H4=[1,-20,90,-140,70];H5=[-1,30,-210,560,-630,252]
def main():
 g=inv(T);x=1-g;h4=at(H4,x);h5=at(H5,x);inv(h4);inv(h5);A=[r(v*h4-(H4[i]if i<5 else 0)*h5)for i,v in enumerate(H5)];C=2-4*g
 B=[r((-1)**i*sum((comb(j,i)*A[j]*C**(j-i)for j in range(i,6)),P([])))for i in range(6)]
 a,b=A,B;u=[P([1])];v=[];w=[];s=[P([1])];degrees=[]
 while b:
  degrees.append(len(a)-1);d,t=div(a,b);a,b=b,t;u,w=w,su(u,mul(d,w),True);v,s=s,su(v,mul(d,s),True)
 degrees.append(len(a)-1);assert degrees==[5,5,4,3,2,1,0];ic=inv(a[0]);u=scale(u,ic);v=scale(v,ic);assert su(mul(A,u),mul(B,v))==[P([1])]
 print('complete Q(q)[X] degree descent',degrees,'original Bezout checked',sha256(str([u,v]).encode()).hexdigest())
 for j in range(8):
  e=at(A,r(g*(1+j*q)));assert (j==7)==e.is_zero()
  if j<7:inv(e)
 print('all seven early fixed level readings units; terminal zero; no permitted reflected pair for any embedding')
if __name__=='__main__':main()
