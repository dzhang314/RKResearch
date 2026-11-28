#!/usr/bin/env python3
from fractions import Fraction as F
import sys
sys.path.insert(0,sys.argv[2])
from inverse_chart import *
from sympy import QQ,Poly,symbols,factor,expand,cancel,discriminant
from sympy.polys.fields import field
def check_G0():
 K,c,f,t=field("c f tau",QQ)
 U,W,k0,l0,k1,l1,Ks=setup(c,[t,-c+(delta(c)-1)*t/c,1],f)
 J0,J1,J2=[h[0]for h in Ks]
 assert J2==c*J1/2
 assert Ks[2][1]-c*Ks[1][1]/2==J1-c*J0/2
 print("symbolic c,f,tau: G0(0)=J1-c*J0/2 for the p=0 head direction; hence linear nonzero R solution when c*rho=2")
def check_early_zero():
 K,f=field("f",QQ)
 c=K(F(1,2))
 G=mul([1,-1],nodes([0,0,c,c]))
 m=[moment(G,i)for i in range(5)]
 q=[m[i+1]-f*m[i]for i in range(4)]
 D=q[1]*q[1]-q[0]*q[2]
 g=(q[1]*q[2]-q[0]*q[3])/D
 h=(q[2]*q[2]-q[1]*q[3])/D
 P=336*f**4-720*f**3+507*f*f-130*f+11
 assert g*g-4*h==P/(12*(9*f*f-10*f+2)**2)
 p=[11,-130,507,-720,336]
 for a,b in [(i,1)for i in range(25)]+[(1,5*i)for i in range(5)]:
  r=3*sum(x*a**j*b**(4-j)for j,x in enumerate(p))%25
  assert r not in {s*s%25 for s in range(25)}
 print("centered E00=0 gives the quartic late square covered projectively modulo 25, no solution")
def transferred():
 k,f,D=symbols('k f D')
 r=QQ(13,2)+QQ(5,8)*(1-3*f)/(12*f*f-15*f+1)
 # c=1/2, D=1/8, head transports with numerator vanishing at 0 or c.
 p0=(D+5-k*k-D/k**2).subs(D,QQ(1,8))
 p1=((3*D*k**4+4*D*k**3+D*k**2+4*k**4-12*k**3-19*k**2-8*k-1)/(k*k*(2*k+1)**2)).subs(D,QQ(1,8))
 expected=[[59,0,1368,0,8928,0,10944,0,3776],
           [3776,60416,433856,1822976,4894688,8589056,9608792,6259040,1815451]]
 for v,cf,p,n in zip([p0,p1],expected,[3,3],[9,9]):
    h=Poly(cancel(v-r).as_numer_denom()[0],f,k).primitive()[1]
    d=discriminant(h.as_expr(),f)
    e=sum(3*u*k**i for i,u in enumerate(cf))
    assert Poly(d,k).monic()==Poly(e,k).monic()
    assert sqrtq(F(Poly(d,k).LC()/Poly(e,k).LC()))
    for a,b in [(i,1)for i in range(n)]+[(1,i)for i in range(0,n,p)]:
      r0=sum(3*x*a**i*b**(8-i)for i,x in enumerate(cf))%n
      assert r0 not in {j*j%n for j in range(n)}
 print("centered uniform fractional-linear transports closed by two exact projective square tests, mod9")
if __name__=="__main__":
 check_G0()
 check_early_zero()
 transferred()
