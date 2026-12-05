#!/usr/bin/env python3
from pathlib import Path
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
from fractions import Fraction
from math import lcm,factorial
from functools import reduce
import flint,sympy as sp
prev=Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-projective-inlet-reduction'/'check.py'
ss=spec_from_file_location('coverproof',prev);cover=module_from_spec(ss);ss.loader.exec_module(cover)
C=cover.C;z,r,t,x=C.gens();p=65537;P=cover.P;rad=cover.sq
def chow(u,v):
 h={(i,j):u[i]*v[j]-u[j]*v[i] for i,j in combinations(range(4),2)};a,b,c,d,e,f0=[h[key] for key in [(2,3),(1,3),(1,2),(0,3),(0,2),(0,1)]]
 return a*((c+d)*f0-e**2)+b*(-b*f0+c*e)+c*(b*e-c*(c+d))

def pencil():
 s=cover.old.s
 # The unadjusted derivative polynomial and E are the genuine two coefficients of the affine correction.
 Z,R,Y=s.z,s.r,s.Y;qr=(-18*Z**3+66*Z**2-60*Z)+(9*Z**3-21*Z**2-8*Z+20)*R-2*(3*Z**2-9*Z+4)*R**2
 E=sp.Poly(s.E(Y),Y);ass=[sp.Poly(sp.cancel(300*qr**2*s.poly.nth(i-1)/i),Z,R,domain='ZZ') for i in range(2,7)];bet=[sp.Poly(sp.cancel(60*E.nth(i-1)/i),Z,R,domain='ZZ') for i in range(2,7)]
 co=[[C.from_dict({(int(i),int(j),4-k,0):int(v) for (i,j),v in q.terms()}) for k,q in enumerate(w)] for w in [ass,bet]]
 m=[[Fraction(factorial(i)*factorial(j),factorial(i+j+1)*v) for i in range(2,7)] for j,v in zip(range(2,6),[1,3,8,20])];L=lcm(*(v.denominator for row in m for v in row));m=[[int(L*v) for v in row] for row in m]
 hs=[[sum((u*n for u,n in zip(w,mr)),C.constant(0)) for mr in m] for w in co]
 ps=[hs[0][i]*hs[1][j]-hs[0][j]*hs[1][i] for i,j in combinations(range(4),2)]
 gc=reduce(lambda a,b:a.gcd(b),ps);assert gc==18000*t
 raw,rem=divmod(chow(*hs),gc**3);assert not rem;q=raw//raw.content()
 assert q.degrees()==(21,15,18,0) and len(q.to_dict())==5044 and int(q(6,187,1004,230))%1009==442
 assert [(f.degrees(),e) for f,e in q.factor()[1]]==[(q.degrees(),1)]
 print('primitive twisted-cubic Chow section: no tenth clock, degrees (21,15,18); 5,044 terms, irreducible over Q; probe 442 mod 1009')
 return q
def convert(f):
 rows={}
 for (a,b,c,x),n in f.items():
  assert not x
  rows.setdefault((b,c),{})[a]=n%p
 return {k:P([d.get(i,0) for i in range(max(d)+1)]) for k,d in rows.items()}
def poles(f,ps,k):
 f=rad(f);sur=[]
 for h,e in f.factor()[1]:
  K=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)(list(map(int,h))),fq_type='FQ_NMOD');R=flint.fq_default_poly_ctx(K);gg=R([])
  for q in ps:
   z0=max(u[k] for u in q);d={}
   for m,n in q.items():
    if m[k]==z0:
     y=m[3-k];d.setdefault(y,{})[m[0]]=n%p
   co=[]
   for j in range(1+max(d)):
    a=d.get(j,{});rr=P([a.get(i,0) for i in range(1+max(a,default=-1))]);co.append(K(list(map(int,rr%h))))
   gg=gg.gcd(R(co))
  if gg.degree()>0:sur.append(h)
  print('pole test',k,h.degree(),gg.degree(),flush=True)
 return reduce(lambda u,v:u*v,sur,P([1]))

def main():
 # Verify the univariate Bezout determinant convention on general cubics.
 ss=sp.symbols('a:4');tt=sp.symbols('b:4');Y=sp.Symbol('Y');a=sum(c*Y**i for i,c in enumerate(ss));b=sum(c*Y**i for i,c in enumerate(tt))
 w=lambda i,j:ss[i]*tt[j]-ss[j]*tt[i]
 B=sp.Matrix([[w(0,1),w(0,2),w(0,3)],[w(0,2),w(0,3)+w(1,2),w(1,3)],[w(0,3),w(1,3),w(2,3)]])
 direct=sp.resultant(a,b,Y);sg=sp.expand(direct-B.det());assert not sg or not sp.expand(direct+B.det())
 q=pencil();ds=[cover.trf(f) for f in [cover.d['M'],cover.T,cover.d['fr'],cover.d['R3'],q]]
 z0=cover.full_zero_sections();assert z0.degree()==251;ss=[convert(g) for g in ds];keep=P([1]);report=[]
 for h,e in z0.factor()[1]:
  n,sol=cover.run(h,ss);report.append((h.degree(),bool(sol)))
  if sol:keep*=h
 print('finite-affine z residue orbit degrees kept/rejected:',sorted(report))
 assert keep.degree()==14
 tlead=cover.clock(ds[1],2,81);left=poles(P([24772,1])*P([40760,1]),ds,1);right=poles(tlead,ds,2)
 assert left.degree()==0 and right.degree()==10
 union=keep*right//keep.gcd(right);assert keep.gcd(right)==P([0,1]) and union.degree()==23
 assert max(h.degree() for h,e in union.factor()[1])==2
 print('all 218-, 8- and 3-degree original affine residues excluded; 14 finite affine z residues, 10 t-pole z residues, overlap only 0')
 print('23 finite z candidates over F_65537^2, or 24 projectively; no r-pole or x-pole over finite z')
if __name__=='__main__':main()
