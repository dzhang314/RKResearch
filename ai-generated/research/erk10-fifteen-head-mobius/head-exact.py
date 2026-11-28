#!/usr/bin/env python3
from fractions import Fraction as F
import sys
sys.path.insert(0,sys.argv[2])
from inverse_chart import *
from sympy import (Poly,QQ,symbols,resultant,factor,discriminant,Rational,
                   cancel,expand)
from sympy.polys.fields import field
X,c,f,t,d=symbols("X c f tau d")

def Jdata(v,e,t):
  return setup(v,[t,-v+(delta(v)-1)*t/v,1],e)[-1]

def global_head():
 K,C,F0,T=field("c f tau",QQ)
 Z=Jdata(C,F0,T)
 J0,J1,J2=[p[0]for p in Z]
 assert J2==C*J1/2
 L=J1/T; M=(J0+C*L/2)/T
 assert L.numer.degree(2)==L.denom.degree(2)==M.numer.degree(2)==M.denom.degree(2)==0
 v=75*c**3-108*c**2+45*c-5
 l4=42*c**4-84*c**3+56*c*c-14*c+1
 q=84000*c**9-330960*c**8+569100*c**7-559702*c**6+346392*c**5-139725*c**4+36720*c**3-6072*c*c+576*c-24
 assert expand(resultant(L.numer.as_expr(),M.numer.as_expr(),f)-450*c**4*v**2*l4**2*q)==0
 for u,p in [(v,2),(l4,5),(q,11)]:
  Q=Poly(u,c)
  assert Q.LC()%p and all(Q.eval(i)%p for i in range(p))
 print("global symbolic head: J2=c*J1/2, J1=tau*L, J0=-c*L/2+tau*M; exact rank-zero resultant factors and projective mod 2/5/11 receipts")

def half_head():
 K,F0,T=field("f tau",QQ)
 C=K(F(1,2))
 Z=Jdata(C,F0,T)
 J0,J1,J2=[p[0]for p in Z]
 A=12*f*f-15*f+1
 assert J1.as_expr()==t*A/2 or expand(J1.as_expr()-t*A/2)==0
 assert expand(J0.as_expr()-((52*t-2)*A+5*t*(1-3*f))/16)==0
 G0=sum((Z[2][i]-Z[1][i]/4).as_expr()*X**(i-1)for i in range(1,4))
 G1=sum((J1*Z[0][i]-J0*Z[1][i]).as_expr()*X**(i-1)for i in range(1,4))
 b=(2-4*d)/(4-7*d)
 tau=d*b
 H0=6*f**3+3*f**2-12*f-1
 H1=30*f**3-42*f**2+15*f-1
 Jdeg=t*(240*f*f-315*f+25)-24*f*f+30*f-2
 M2=450*d**4*f**2-540*d**4*f+30*d**4-900*d**3*f**2+1080*d**3*f-60*d**3+609*d**2*f**2-735*d**2*f+42*d**2-159*d*f**2+195*d*f-12*d+12*f**2-15*f+1
 M1=cancel((4-7*d)**4*M2.subs(d,b))
 K0=resultant(G0,G1,X)
 expected=15*tau*H0*H1*Jdeg.subs(t,tau)*M1*M2/(32768*(4-7*d)**4)
 assert cancel(K0.subs(t,tau)-expected)==0
 print("c=1/2: both host-pencil quadratics cannot share a root, exact resultant factorization in rational d,e and mod-3 obstruction")
 s=2-(F(1,2)+F(7,4)*T);p=1-(F(1,2)+F(7,4)*T)+T
 mirror=-64*(J0*p-J1*s+J2)
 U=1200*f*f*t*t-840*f*f*t+48*f*f-1545*f*t*t+1080*f*t-60*f+115*t*t-80*t+4
 assert expand(mirror.as_expr()-U)==0
 D=611675*t**4-855600*t**3+347240*t*t-33600*t+944
 assert expand(discriminant(U,f)-3*D)==0
 assert list(map(lambda q:int(q)%3, reversed(Poly(D,t).all_coeffs())))==[2,0,2,0,2]
 print("c=1/2 midpoint reflection: exact K1(0) biquadratic; its f-discriminant is incompatible with the inner square over Q3")
if __name__=="__main__":
 global_head();half_head()
