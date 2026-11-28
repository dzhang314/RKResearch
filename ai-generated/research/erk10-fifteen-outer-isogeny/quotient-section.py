#!/usr/bin/env python3
"""Invariant late parameter projection from both reciprocal quartics."""
import sys
from pathlib import Path
sys.path.insert(0,sys.argv[2])
from inverse_chart import *
from sympy import QQ,Poly,symbols,primerange
from sympy.polys.fields import field
from importlib.util import spec_from_file_location,module_from_spec
s=spec_from_file_location('sd',Path(sys.argv[2]).resolve().parent/'erk10-fifteen-outer-sections'/'split-direction-outer.py')
sd=module_from_spec(s);s.loader.exec_module(sd)
def Kc(c,f):
 D=delta(c);w=(D-1)/c
 A=setup(c,[1,-c+w,1],f)[-1]
 J0,J1,J2=[v[0]for v in A]
 rho0=J0/J1+c/2
 t=c*c/(2*(c*rho0-2))
 U,W,k0,l0,k1,l1,A=setup(c,[t,-c+w*t,1],f)
 M=[A[2][i]-c*A[1][i]/2 for i in range(4)]
 assert not M[0] and not M[1]
 R=-M[2]/M[3]
 return U,W,R,-val(U,R)/val(W,R)
def get_lam(T,W):
 # Monic cubic discriminant of U_*+lambda W via its coefficient formula.
 C=[ [T[i],W[i]]for i in range(3)]
 c,b,a=C
 disc=add(add(mul(mul(a,a),mul(b,b)),scale(mul(b,mul(b,b)),-4)),
     add(scale(mul(mul(a,mul(a,a)),c),-4),
         add(scale(mul(c,c),-27),scale(mul(mul(a,b),c),18))))
 return disc
def normalize(T):
 Q=sd.Quartic([u/T[-1]for u in reversed(T)],F(0),T[-1]/T[-1])
 P=Q.to_E((T[-1]*0,-T[-1]/T[-1]))
 assert P
 return Q,P
def successive(Q,P,n):
 S=None
 for i in range(1,n+1):
  S=Q.E.add(S,P)
  a=Q.from_E(S)
  if a and a[0]:
   q=1/a[0]
   yield i,q,a
def sections(c,f,n):
 U,W,R,L=Kc(c,f)
 F1,F0,TR=sd.synthetic(U,W,f)
 D=get_lam(U,W)
 assert D[-1]==W[2]**2*TR[-1]
 Q0,P0=normalize(TR)
 Q1,P1=normalize(D)
 print("inherited lambda degree",L.numer.degrees(),L.denom.degrees(),flush=True)
 Es={i:la for i,la,_ in successive(Q1,P1,n)}
 for i,r,a in successive(Q0,P0,n):
    la=-val(U,r)/val(W,r)
    if i in Es:
      assert Es[i]==la
    G=la-L
    print("multiple",i,"lambda degree",la.numer.degrees(),la.denom.degrees(),"intersection",G.numer.degrees(),flush=True)
    if len(f.field.gens)==1:
      P=Poly(G.numer.as_expr(),symbols('f')).clear_denoms()[1].primitive()[1]
      fcts=P.factor_list()[1]
      print("factored degrees",[(K.degree(),e)for K,e in fcts],"rational roots",P.ground_roots(),flush=True)
      checks=[]
      for K,e in fcts:
       no_root=None
       for p in primerange(2,5000):
        if K.LC()%p and all(K.eval(a)%p for a in range(p)):
         no_root=p; break
       checks.append(dict(degree=K.degree(),exponent=e,coeff=list(map(int,K.all_coeffs()[::-1])),rootless_projective_prime=no_root))
      print("projective projectors",[(d['degree'],d['rootless_projective_prime'])for d in checks],flush=True)
      if G.numer.degree()>0:
       import json
       with open("centre-m"+str(i)+".json","w")as outf:
        json.dump(dict(c=str(c),i=i,numerator=list(map(int,P.all_coeffs()[::-1])),factors=checks),outf,indent=2);outf.write("\n")
if __name__=="__main__":
 K,f=field('f',QQ)
 sections(K(F(sys.argv[3])),f,int(sys.argv[4]))
