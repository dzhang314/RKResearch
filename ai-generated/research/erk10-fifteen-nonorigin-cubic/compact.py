#!/usr/bin/env python3
"""Compact non-origin tail-direction and true reciprocal checks for a rational outer mesh."""
from fractions import Fraction as F
from pathlib import Path
from itertools import permutations
from math import gcd
from collections import Counter
import argparse,sys
sys.path.insert(0,sys.argv[1])
from spectrum import nodes,moment,cubic,head,nonlinear,Reject,require,mul,add,scale,val,sqrtq,distinct
from unified import tail,matrix,sumprod,two
import literal
import sympy as S

t,Y=S.symbols("tau Y")
R=S.QQ.poly_ring(t)
x=R.gens[0]
qq=lambda z:R.convert(S.Rational(z.numerator,z.denominator))
Ydom=R.poly_ring(Y)
y=Ydom.gens[0]
P0=lambda vals:sum((Ydom.ring.ground_new(z)*y**j for j,z in enumerate(vals)),Ydom.zero)
JJ=lambda G,n=0:sum((a/qq(F(j+n+1)) for (j,),a in G.items()),R.zero)
def shift(P,k):return (y**k)*P
def mod(p,Q,Delta):
    # Use coefficient polynomial pseudo-remainder to avoid division by Delta.
    return p.prem(Q)
def eq_poly(P):return S.Poly(R.to_sympy(P),t,domain=S.QQ)
def conv(Z):return Ydom.ring.ground_new(Z)
def det(M):
 a,b,c=M
 return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def co(P,j):return P.get((j,),R.zero)

def compact(c,g,r,verify=False):
 D=tail(c,g,r)
 require(not D["origin"],"origin")
 f,h = D["f"],D["h"]
 B=P0(list(map(qq,nodes([F(0),F(1),c]))))
 T=P0(list(map(qq,D["T"])))
 V=P0(list(map(qq,cubic(c))))
 W=P0(list(map(qq,nodes([F(0),c,r]))))
 U=P0(list(map(qq,D["H"][1:])))
 a1,a2=map(qq,(D["k"],D["ell"]))
 P=P0([x,-qq(c)+qq(D["omega"])*x,R.one])
 M0=matrix(D,F(0))
 M1=matrix(D,F(1))
 rows=[[qq(q0)+x*qq(q1-q0)for q0,q1 in zip(a,b)]for a,b in zip(M0,M1)]
 u,v,w=rows[0]; j,k,l=rows[2]
 assert rows[0]==[-qq(c)*z for z in rows[1]]
 Delta=u*k-v*j
 require(Delta,"head_pivot_identically_zero")
 Ns=v*l-w*k
 Np=w*j-u*l
 Q= P0([Np,-Ns,Delta])*P
 assert co(Q,4)==Delta
 # Tail cardinals modulo the tail cubic, before using Cramer coefficients.
 def nupol(F):
    n=F.degree()
    return Ydom.ring.from_dict({(i,):sum((co(F,j)*JJ(B,j-1-i) for j in range(i+1,n+1)),R.zero)
                               for i in range(n)})
 def nucard(Ph,F):
    n=F.degree()
    return Ydom.ring.from_dict({(i,):sum((co(F,j)*JJ(B*Ph,j-1-i) for j in range(i+1,n+1)),R.zero)
                               for i in range(n)})
 MU= nucard(Q,T)
 L=(MU*U)%T
 assert co(L,2)==JJ(B*Q*U)
 assert not co(L,2)
 C=a1*co(L,1)-a2*co(L,0)
 assert not C or C.degree()<=3
 # Any rank-two head solve with tail direction implies the following
 # full three-row compatibility determinant. Its degree never exceeds 3.
 def dir_row(F):
   Z=(nucard(F,T)*U)%T
   return a1*co(Z,1)-a2*co(Z,0)
 r3=[dir_row((-y)*P),dir_row(P),dir_row(y*y*P)]
 assert det([rows[0],rows[2],r3])==C
 # Linear remainder after multiplying nu_V by W=y(y-c)(y-R).
 Q0=JJ(B*V*Q)
 Q1=JJ(B*V*Q,1)
 Q2=JJ(B*V*Q,2)
 Vrem=nucard(W*V,Q)-conv(Q0)*y*y-conv(Q1-qq(c+r)*Q0)*y-conv(Q2-qq(c+r)*Q1+qq(c*r)*Q0)
 assert not co(Vrem,3) and Vrem.degree()<=2
 # N0(Y)=p-(c-s+2p/c)Y. The homogeneous evaluation also retains
 # a leading-degree-drop by testing the coefficient at infinity.
 n=qq(c)*Delta-Ns+qq(2/c)*Np
 P7=n*n*co(Vrem,0)+n*Np*co(Vrem,1)+Np*Np*co(Vrem,2)
 assert not P7 or P7.degree()<=7
 if verify:
    # Exact divisibility uses no root specialization and checks the Vrem formula.
    assert mod(W*nucard(V,Q)-Vrem,Q,Delta)==0
 return D,Delta,Ns,Np,C,P7

def sat(g,by):
    while g:
        d=R.gcd(g,by)
        if d.degree()==0:return g
        g=R.exquo(g,d)
    return g

def printcases():
   triples=[
    ("1/2","2/3","1/4"),("1/2","1/4","2/3"),("2/3","1/2","3/4"),
    ("2/3","3/4","1/2"),("1/2","1/3","2/3"),("2","1/2","3/4"),
    ("-1","1/2","3/4"),("-2","-1","1/4"),("1/3","2/5","3/5"),
   ]
   for v in triples:
      c,g,r=map(F,v)
      D,delta,ss,pp,C,P7=compact(c,g,r,verify=True)
      G=R.gcd(C,P7)
      print("outer",v,"h,f",D["h"],D["f"],"C degrees",C.degree(),P7.degree(),
            "gcd",G.degree(),"saturated",sat(G,delta*x*pp).degree(),flush=True)
      if G.degree()>0:
          print("gcd polynomials",[(p.degree(),e)for p,e in eq_poly(G).factor_list()[1]],flush=True)
      print("C factor degrees",[(p.degree(),e)for p,e in eq_poly(C).factor_list()[1]],flush=True)
def main():
   printcases()
if __name__=='__main__':main()
