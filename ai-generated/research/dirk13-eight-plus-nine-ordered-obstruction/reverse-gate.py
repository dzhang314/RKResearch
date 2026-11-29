"""Exact three-variable certificate in Q(t,a,d), alternative exceptional k,t certificate, and the small base-pivot reductions."""
from calc import *
def generic():
 t=t0
 J=1+6*a*(t-1);A=1-6*a+6*d*t;H=d*t+d-a
 B=-12*a*a+12*a*d*t-6*a*d+2*a+d*t+d
 F=-24*a*a+24*a*d*t-12*a*d-2*a*t+10*a+2*d*t*t-2*d*t+2*d-1
 P0=a*a-2*a*d*t+4*a*d+d*d*t*t-4*d*d*t+d*d-d
 W4,W5,W6=(n*P0+d*A for n in (4,5,6))
 y=[z,o,t];g=[z,o/6,t/6+a*t*(t-1)]
 S,p0,K,D,E,U,C=dp(y,g)
 eq=K*d**2+D*d+E
 assert len(eq.c)==2 and 12*J*eq[0]==-A*B and 4*J*eq[1]==d*F
 u=-eq[0]/eq[1];g3=p0(u)+d*S(u)
 assert 54*d**2*F**3*g3==-J*B*W4*A**3
 y.append(u);g.append(g3);S,p0,K,D,E,U,C=dp(y,g);C,U=C[0],U[0]
 r=K*C**2+D*C*U+E*U**2
 assert not (r*(3600*J*W4**2)-Y**2*(Y*(6*P0)+A*H)**2*(d*F)).c
 x4=-A*H/(6*P0)
 assert C(x4)*(120*J*P0*W4)==-d*H*A*F*W6
 q=C(x4)/U(x4);g4=p0(x4)+q*S(x4)
 y.append(x4);g.append(g4);S,p0,K,D,E,U,C=dp(y,g)
 V=C[0]*U[1]-C[1]*U[0]
 assert not (V-Y**2*(Y-x4)**2*V[4]).c
 assert 30*W4*W5*V[4]==P0**2*q
 print('Q(t,a,d): third equation and nonzero-relevant g3 factors checked; fourth equation is the exact square Y²(6 P Y + A H)².')
 print('Q(t,a,d): on ordinary fourth pivot, V(Y)=Y²(Y−x4)² V4 and 30 W4 W5 V4=P² delta4.')
def exceptional():
 t=t0;h=a;D0=h*h+3*h+1;dd=5/(6*D0);aa=dd*(t+h)
 y=[z,o,t];g=[z,o/6,t/6+aa*t*(t-1)]
 S,p0,K,D,E,U,C=dp(y,g);eq=K*dd**2+D*dd+E;u=-eq[0]/eq[1];gg=p0(u)+dd*S(u)
 y.append(u);g.append(gg);S,p0,K,D,E,U,C=dp(y,g);x=o-h
 assert not U[0](x) and not C[0](x)
 q,l,m=K(x),D(x),E(x);assert l*l==4*q*m
 B1=5*t*h+5*t+3*h*h-h-2;J1=5*t*t+5*t*h-5*t+h*h-2*h+1
 F=-24*aa*aa+24*aa*dd*t-12*aa*dd-2*aa*t+10*aa+2*dd*t*t-2*dd*t+2*dd-1
 assert 3*D0**2*F==-(h-1)**2*B1
 assert 6*D0*g[2]==t*J1
 assert 72*J1*D0**2*m==-5*B1*(h-1)**2
 beta=-l/(2*q);y.append(x);g.append(p0(x)+beta*S(x))
 S,p0,K,D,E,U,C=dp(y,g);V=C[0]*U[1]-C[1]*U[0]
 assert not (V-Y**2*(Y-x)**2*V[4]).c and 60*V[4]==beta
 print('Q(t,k): W6=0 gives x4=1−k; the quadratic has discriminant identically zero, nonzero admissible constant, and exactly one slope.')
 print('Q(t,k): the same fifth eliminant holds with 60 V4=delta4 != 0.')
def base_pivots():
 import sympy as s
 t,a,d=s.symbols('t a d');J=1+6*a*(t-1);A=1-6*a+6*d*t;H=d*t+d-a
 B=-12*a*a+12*a*d*t-6*a*d+2*a+d*t+d
 F=-24*a*a+24*a*d*t-12*a*d-2*a*t+10*a+2*d*t*t-2*d*t+2*d-1
 P0=a*a-2*a*d*t+4*a*d+d*d*t*t-4*d*d*t+d*d-d
 def eq(x,y):assert s.expand(x-y)==0
 eq(F.subs(a,d*t+s.Rational(1,6)),-t*(6*d-1)**2/3)
 eq(s.resultant(F,B,d),(t+1-6*a)*J)
 eq(F.subs(a,(t+1)/6),t*t*(6*d-1))
 eq(P0.subs(a,d*t+s.Rational(1,6)),(6*d-1)**2/36)
 eq(P0.subs(a,d*(t+1)),d*(6*d-1))
 print('Q[t,a,d]: all vanishing third/fourth time pivots reduce to a zero cubic at site 2, or the global initialized cubic case.')
if __name__=='__main__':base_pivots();generic();exceptional()
