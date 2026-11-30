"""Paid singular diagonal and its exact two-head irreducibility certificates."""
from pathlib import Path
import sys,sympy as sy
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-nine-active-constant-reverse-diagonal-finite'))
from front import *
def diag(p,vv,fr):
 d,n=front(fr)[3:5];d,n,q=map(lambda z:mod(z,p,vv),(primitive(div(d,g*g)),n,singular(fr)));qr=q.to_dict();return d,n,nmod_poly([int(qr.get((0,j,0),0)) for j in range(22)],p)
def irr(fr):
 p,vv=((20807,102) if fr else (20431,3429));assert sy.isprime(p) and 2*vv**2%p==1;_,_,q=diag(p,vv,fr);q=q/q.leading_coefficient();X=nmod_poly([0,1],p)
 assert q.degree()==21 and pow(X,p**21,q)==X and (pow(X,p**3,q)-X).gcd(q)==1 and (pow(X,p**7,q)-X).gcd(q)==1
 print('genuine original irreducible degree-21 singular diagonal',fr,p,vv,flush=True)
def residues(p,vv,fr):
 D,N,q=diag(p,vv,fr);pic=lambda P,g0:nmod_poly([sum(int(z)*pow(g0,j,p) for (i,j,k),z in P.to_dict().items() if k==l)%p for l in range(P.degrees()[2]+1)],p);out=[]
 assert q.degree()==21 and q.gcd(q.derivative())==1
 for gg,mu in sorted(q.roots(),key=lambda a:int(a[0])):
  g0=int(gg);d,n=pic(D,g0),pic(N,g0);ss=d.gcd(n)
  assert mu==1 and d.degree()==n.degree()==3 and ss.degree()==1;out.append((g0,-int(ss[0])*pow(int(ss[1]),-1,p)%p))
 assert out;return out
