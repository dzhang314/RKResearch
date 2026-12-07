#!/usr/bin/env python3
"""Independent exact-rational polynomial replay of the finite perturbation theorem."""
from fractions import Fraction as Q
import json

ZERO=()
def trim(x):
 x=list(x)
 while x and not x[-1]:x.pop()
 return tuple(x)
def add(x,y):return trim([(x[i]if i<len(x)else Q(0))+(y[i]if i<len(y)else Q(0))for i in range(max(len(x),len(y)))])
def scale(a,x):return trim([a*v for v in x])
def sub(x,y):return add(x,scale(-1,y))
def mul(x,y):
 if not x or not y:return ZERO
 z=[Q(0)]*(len(x)+len(y)-1)
 for i,a in enumerate(x):
  for j,b in enumerate(y):z[i+j]+=a*b
 return trim(z)
def shift(x):return (Q(0),)+x if x else ZERO
def cut(x,N):return trim(x[:N+1])
def mass(x,r,N=0):return sum((abs(a)*r**i for i,a in enumerate(x)if i>=N),Q(0))
def sm(xs):
 a=ZERO
 for v in xs:a=add(a,v)
 return a
Y=Q(1,3);H=Q(1,16)
A=((),(Q(1,2),),(Q(0),Q(1,2)),(Q(0),Q(0),Q(1)))
b=(Q(1,6),Q(1,3),Q(1,3),Q(1,6))
D=((),(Q(3,8),),(Q(0),Q(-1,3)),(Q(0),Q(0),Q(2,5)))
d=(Q(1,7),Q(-1,5),Q(2,9),Q(-1,8))
def f(x):
 z=add((Y,),x);return add((Q(1),),mul(z,z))
def fp(x,v):return scale(2,mul(add((Y,),x),v))
def gp(s):return 2*Y+2*s
def fpair(x,v,u):
 # Independently obtained exact identity for this quadratic field.
 return f(x),add(fp(x,v),scale(u,mul(v,v)))
def direct(A,b):
 K=[];X=[]
 for row in A:
  x=scale(H,shift(sm(scale(a,v)for a,v in zip(row,K))));X.append(x);K.append(f(x))
 return X,scale(H,shift(sm(scale(a,v)for a,v in zip(b,K))))
def pair(u):
 Ah=tuple(tuple(a+u*c for a,c in zip(row,D0))for row,D0 in zip(A,D));bh=tuple(a+u*c for a,c in zip(b,d))
 P=[];V=[];K=[];L=[]
 for row,rowh,dr in zip(A,Ah,D):
  x=scale(H,shift(sm(scale(a,v)for a,v in zip(row,K))))
  v=scale(H,shift(sm(add(scale(a,z),scale(c,w))for a,c,z,w in zip(rowh,dr,L,K))))
  P.append(x);V.append(v);a,c=fpair(x,v,u);K.append(a);L.append(c)
 out=scale(H,shift(sm(add(scale(a,z),scale(c,w))for a,c,z,w in zip(bh,d,L,K))))
 return P,V,out,Ah,bh
def derivative():
 # Independent ordinary directional derivative of the entire explicit step.
 X,K=[],[];VV,KK=[],[]
 for row,dr in zip(A,D):
  x=scale(H,shift(sm(scale(a,v)for a,v in zip(row,K))))
  v=scale(H,shift(sm(add(scale(a,z),scale(c,w))for a,c,z,w in zip(row,dr,KK,K))))
  X.append(x);VV.append(v);K.append(f(x));KK.append(fp(x,v))
 return VV,scale(H,shift(sm(add(scale(a,z),scale(c,w))for a,c,z,w in zip(b,d,KK,K))))
def bound(P,V,out,Ah,bh,u,N,r):
 X=[cut(x,N)for x in P];W=[cut(x,N)for x in V]
 Z=[fpair(x,v,u)for x,v in zip(X,W)]
 e=[];h=[];F=[];G=[];bp=[];dp=[]
 for i,(row,rowh,dr)in enumerate(zip(A,Ah,D)):
  ei=H*r*sum(abs(a)*b0 for a,b0 in zip(row,F))
  hi=H*r*sum(abs(a)*b0+abs(c)*b1 for a,c,b0,b1 in zip(rowh,dr,G,F))
  assert mass(sub(P[i],X[i]),r)<=ei and mass(sub(V[i],W[i]),r)<=hi
  s=mass(X[i],r);w=mass(W[i],r)
  b0=gp(s+ei)*ei
  b1=gp(s+ei+u*(w+hi))*hi+2*ei*w
  F.append(mass(Z[i][0],r,N)+b0);G.append(mass(Z[i][1],r,N)+b1)
  bp.append(b0);dp.append(b1);e.append(ei);h.append(hi)
 J=H*r*sum(abs(a)*x+abs(c)*y for a,c,x,y in zip(bh,d,dp,bp))
 center=scale(H,shift(sm(add(scale(a,z[1]),scale(c,z[0]))for a,c,z in zip(bh,d,Z))))
 err=sub(out,center)
 assert not any(err[:N+2])
 assert mass(err,r)<=J
 for h in (r,r/2,r/4):assert abs(sum(a*h**i for i,a in enumerate(err)))<=J*(h/r)**(N+2)
 return J,mass(err,r)
def implicit_midpoint():
 from math import isqrt
 H0=Q(1,8);a=Q(1,2);ad=Q(1,3);bd=Q(-1,7);N=3
 e=Q(2)**(-18);h=Q(2)**(-15);out=[]
 def sqrti(x,bits=320):
  den=1<<bits;k=isqrt((x.numerator<<(2*bits))//x.denominator)
  assert Q(k,den)**2<=x<Q(k+1,den)**2
  return Q(k,den),Q(k+1,den)
 def branch(c,z):
  w=c*z;l,u=sqrti(1-4*w*w)
  return (1-u)/(2*w),(1-l)/(2*w)
 def evalp(P,x):return sum((p*x**i for i,p in enumerate(P)),Q(0))
 for u in (Q(0),Q(2)**(-8),Q(2)**(-16),Q(2)**(-32),Q(2)**(-53),Q(2)**(-113)):
  ah=a+u*ad;bh=1+u*bd;c=H0*a;ch=H0*ah;cd=H0*ad
  P=(Q(0),c,Q(0),c**3);D=(Q(0),cd,Q(0),cd*(ch*ch+ch*c+c*c))
  F=add((Q(1),),mul(P,P));G=add(scale(2,mul(P,D)),scale(u,mul(D,D)))
  s=mass(P,Q(1));d0=mass(D,Q(1))
  b0=2*(s+e)*e;b1=2*(s+e+u*(d0+h))*h+2*e*d0
  U=mass(F,Q(1),N)+b0;V=mass(G,Q(1),N)+b1
  assert H0*abs(a)*U<=e
  assert H0*(abs(ah)*V+abs(ad)*U)<=h
  J=H0*(abs(bh)*b1+abs(bd)*b0)
  L=scale(H0,shift(add(scale(bh,G),scale(bd,F))))
  # Finite formal coefficient sanity check, independently through degree 31.
  X=[Q(0)];W=[Q(0)]
  for n in range(1,32):
   f0=(Q(1)if n==1 else Q(0))+sum((X[i]*X[n-1-i]for i in range(n)),Q(0))
   g0=sum((2*X[i]*W[n-1-i]+u*W[i]*W[n-1-i]for i in range(n)),Q(0))
   X.append(c*f0);W.append(ch*g0+cd*f0)
  assert tuple(X[:4])==P and tuple(W[:4])==D
  assert mass(X,Q(1),4)<=e and mass(W,Q(1),4)<=h
  for z in (Q(1),Q(1,2),Q(1,4)):
   l,r=branch(c,z)
   if u:
    Lh,Rh=branch(ch,z);A=H0*z*(bh*(1+Lh*Lh)-(1+r*r))/u;B=H0*z*(bh*(1+Rh*Rh)-(1+l*l))/u
   else:
    v0=cd*z*(1+l*l)/(1-2*c*z*l);v1=cd*z*(1+r*r)/(1-2*c*z*r)
    A=H0*z*(2*l*v0+bd*(1+r*r));B=H0*z*(2*r*v1+bd*(1+l*l))
   center=evalp(L,z);j=J*z**(N+2)
   assert center-j<=A<=B<=center+j
   out.append({'u':str(u),'z':str(z),'scaledTailBound':float(j),'verifiedBranch':True})
 assert len(out)==18
 return out
def analytic_exponential():
 from math import factorial
 a=Q(2,3);w=Q(3,4);out={};count=0
 assert Q(1,4)+w==1 and w*a==Q(1,2)
 def expi(x,tol):
  assert 0<x<1
  n=0;t=Q(1);s=t
  while abs(t)>tol:
   n+=1;t*=(-x)/n;s+=t
  v=s+t*(-x)/(n+1)
  return min(s,v),max(s,v),n
 for q in (11,24,53,113,256,512):
  u=Q(2)**(-q);z=a/u;n=z.numerator//z.denominator
  ah=u*(n+int(2*(z-n)>1));d0=(ah-a)/u
  assert abs(d0)==Q(1,3)
  aa=max(a,ah);rec={str(M):{'pairedWithin1Percent':0,'independentWithin1Percent':0,'ratioOverU':[]}for M in (2,4,6,8)};terms=0
  for h in (Q(1,8),Q(1,16),Q(1,32)):
   l,r,n=expi(a*h,u*Q(2)**(-100));lh,rh,m=expi(ah*h,u*Q(2)**(-100));terms=max(terms,n,m)
   lo=w*h*(lh-r)/u;hi=w*h*(rh-l)/u
   assert lo<=hi and lo*hi>0
   for M in (2,4,6,8):
    center=w*h*sum(((-h)**k*d0*sum(ah**j*a**(k-1-j)for j in range(k))/factorial(k)for k in range(1,M+1)),Q(0))
    J=w*abs(d0)*h*h*(aa*h)**M/factorial(M)
    I=w*h*((a*h)**(M+1)+(ah*h)**(M+1))/factorial(M+1)/u
    assert center-J<=lo<=hi<=center+J and center-I<=lo<=hi<=center+I
    a0=rec[str(M)]
    for title,e in [('pairedWithin1Percent',J),('independentWithin1Percent',I)]:
     a0[title]+=int(abs(center)>e and 100*(abs(center)+e)<=101*(abs(center)-e))
    a0['ratioOverU'].append(float(J/I/u));count+=1
  for x in rec.values():x['ratioOverU']=[min(x['ratioOverU']),max(x['ratioOverU'])]
  out[str(q)]={'scaledCoefficientDifference':str(d0),'independentExpTerms':terms,'depths':rec}
 assert count==72
 return {'exactAlternatingReferenceChecks':count,'qUpTo':512,'byPrecision':out}
def main():
 _,base=direct(A,b);d0=derivative();count=0;out={}
 for u in (Q(0),Q(2)**(-8),Q(2)**(-16),Q(2)**(-32),Q(2)**(-53),Q(2)**(-113)):
  P,V,Y,Ah,bh=pair(u)
  if u:
   XX,YY=direct(Ah,bh);assert scale(u,Y)==sub(YY,base)
   assert all(add(x,scale(u,v))==z for x,v,z in zip(P,V,XX))
  else:
   assert V==d0[0] and Y==d0[1]
  rec={}
  for N in (1,2,3,4,5,8,12):
   for r in (Q(1),Q(1,2),Q(1,4)):
    J,T=bound(P,V,Y,Ah,bh,u,N,r);count+=1
    if r==1:rec[str(N)]={'tailBound':float(J),'trueTailMass':float(T)}
  out[str(u)]=rec
 assert count==126
 print(json.dumps({'analyticExponential':analytic_exponential(),'implicitBranchChecks':implicit_midpoint(),'rationalCertificates':count,'u0DirectionalDerivativeExact':True,'finitePairedDirectPolynomialExact':True,'byScale':out},sort_keys=True,separators=(',',':')))
if __name__=='__main__':main()
