#!/usr/bin/env python3
"""Exact ordinary regular-repeat projection to the original second clean clock."""
import sympy as s
X,r,s0,y,W=s.symbols('X r s0 y W')
R=s.Rational;f=s.factor
alpha=(3-4*r)/(2*(r-1))
D=f((10*X*X-12*X+3)/4+alpha*(X-R(1,2))*(X-1))
d0=D.subs(X,0)
rho=R(1,2)-X/3
B=R(1,4)-X*X/2
T=-(X-R(1,2))*(X-R(1,4))
v=lambda c,k:[x**k for x in c]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def rhs(x,d):
  return s.Matrix([x,x*x/2+d,x**3/3+rho.subs(X,x)*d,
      x**4/4+B.subs(X,x)*d,(x-R(1,2))*d/2,T.subs(X,x)*d])
mat=lambda c,d:s.Matrix([v(c,k) for k in range(4)]+[d,[x*y for x,y in zip(c,d)]])
w=lambda c,row,x:f(dot(v(c,4),row)-x**5/5)
z=lambda c,d,row,x:f(dot([g*g*m for g,m in zip(c,d)],row)-R(5,2)*w(c,row,x))
c=[R(0),R(1,2),R(0),R(1),R(1)]
d=[0,-R(1,8),d0,R(1,4),0]
rows=[[],[R(1,2)],[-2*d0,2*d0],[-R(1,2)-1/(4*d0),R(3,2),1/(4*d0)],
  [R(1,6)-1/(24*d0),R(2,3),1/(24*d0),R(1,6)]]
for i in range(1,5):
 assert all(f(e)==0 for e in mat(c[:i],d[:i])*s.Matrix(rows[i])-rhs(c[i],d[i]))
assert w(c[:4],rows[4],R(1))==R(1,120)
assert f(dot([g*g*m for g,m in zip(c[:4],d[:4])],rows[4]))==R(1,48)

row6=mat(c,d).gauss_jordan_solve(rhs(r,D.subs(X,r)))[0].applyfunc(f)
rows.append(list(row6))
c.append(r);d.append(f(D.subs(X,r)))
B3=f(s.interpolate([(c[i],f(z(c[:i],d[:i],rows[i],c[i])/d[i])) for i in [1,2,3,5]],X))
clean7=(mat(c,d).inv()*rhs(r,0)).applyfunc(f)
rows.append(list(clean7));c.append(r);d.append(R(0))
W7=w(c[:6],rows[6],r)
mat8=mat(c,d).col_join(s.Matrix([[x*x*dd-R(5,2)*x**4 for x,dd in zip(c,d)]]))
row8=(mat8.inv()*rhs(X,D).col_join(s.Matrix([B3*D-X**5/2]))).applyfunc(f)
Wraw=f(w(c,row8,X))
vv=[w(c[:i],row,c[i]) for i,row in enumerate(rows)]
sv=[f(dot(row,v(c[:i],5))-c[i]**6/6) for i,row in enumerate(rows)]
D1=s.Poly(D,X).nth(1);D2=s.Poly(D,X).nth(2)
tv=[f(dot(row,[z**3*dd for z,dd in zip(c[:i],d[:i])])-D1*vv[i]-D2*sv[i]) for i,row in enumerate(rows)]
lv=[f(dot(row,vv[:i])) for i,row in enumerate(rows)]
S,T4,Lw=[f(s.interpolate([(c[j],a[j]/vv[j]) for j in [4,6]],X)) for a in [sv,tv,lv]]
Y=s.Dummy()
nodes=[R(0),R(1,2),R(1),r,s0]
aa=[]
for j in nodes:
    pn=s.Poly(s.prod((Y-h)/(j-h) for h in nodes if h!=j),Y)
    aa.append(f(sum(pn.nth(k)*(y**(k+1)/(k+1)+(W if k==4 else 0)) for k in range(5))))
GW=f(s.interpolate([(0,vv[2]/d[2]),(1,(vv[3]-vv[4])/d[3]),(r,(vv[5]-vv[6])/d[5])],X))
da=aa[1]*d[1];ds=aa[4]*D.subs(X,s0)
H3=lambda x:x*(x-1)*(x-r)
JH=s.integrate(s.prod(Y-j for j in nodes),Y).subs(Y,y)
gS=f(JH+(S.subs(X,y)-sum(nodes))*W)
gT=f((T4+D1+D2*S).subs(X,y)*W-(1+r)*R(5,2)*W-da*H3(R(1,2))-ds*H3(s0))
gL=f(Lw.subs(X,y)*W-sum(z*w0 for z,w0 in zip(aa,[0,vv[1],vv[4],vv[6],Wraw.subs(X,s0)]))
              -s.Poly(GW,X).nth(2)*R(5,2)*W+da*GW.subs(X,R(1,2))+ds*GW.subs(X,s0))
lin=lambda g,h:f(g.subs(W,0)*s.diff(h,W)-h.subs(W,0)*s.diff(g,W))

cut=y*y*(y-r)*(y-1)
A=f(lin(gS,gT)*24*(r-1)*(6*r*r-15*r+10)/cut)
B=f(-lin(gS,gL)*12*(6*r*r-15*r+10)/(cut*(y-s0)))
C=f(lin(gT,gL)*40*(r-1)*(6*r*r-15*r+10)/cut)

P2=f((-A.subs(s0,y)/(y-r)).subs(y,s0))
lead=f(s.diff(gS,W))
const0=gS.subs(W,0)
Y0=f(-lead.subs(y,0)/s.diff(lead,y))
J0=f(const0.subs(y,Y0))
F0=s.fraction(J0)[0]
W9=f(-gS.subs({W:0,y:s0})/lead.subs(y,s0))
sp=f(D.subs(X,s0)*H3(s0))
lp=f(W9-Wraw.subs(X,s0)+D.subs(X,s0)*GW.subs(X,s0))
mix=f(sp*gL+lp*gT)
d10=f(lin(gS,mix))
dn=f(d10/(y*y*(y-1)*(y-r)))

Num=s.fraction(dn)[0]
fa=s.factor_list(Num)[1]
K=next(g for g,e in fa if s.degree(g,y)==3)
quot=s.div(K,y-s0,y)
Q2,r0=quot

import flint
t=s.symbols('t')
Q0=6*r*r-15*r+10
LB=f(Q0*s.diff(gS,W))
JB=f(-120*Q0*gS.subs(W,0))
WK=r**3*Q0
D5=lambda z:132*z**5-330*z**4+300*z**3-120*z*z+20*z-1
dco=(r-1)*WK
Rd=r*D5(r*t)-WK*D5(t)
def scale_poly(v):
  z0=LB.subs(y,v)
  w0=JB.subs(y,v)
  return s.Poly(dco*(z0*v*D5(t*v)-w0*D5(t))-(v-1)*w0*Rd,r,s0,y,t).clear_denoms(convert=True)[1].primitive()[1].as_expr()
F0,G0=scale_poly(s0),scale_poly(y)

f1,rem=s.div(G0,y*(y-1)*(y-r),y)
assert rem==0
F1=s.Poly(f1.subs(y,s0),r,s0,y,t).primitive()[1].as_expr()
G1,rem=s.div(f1-f1.subs(y,s0),y-s0,y)
assert rem==0
G1=s.Poly(G1,r,s0,y,t).primitive()[1].as_expr()


import hashlib

assert s.degree(K,r)==7 and s.degree(K,s0)==4 and s.degree(K,y)==3
rem0=f(r0/P2)
assert s.fraction(rem0)[1]==1
assert (s.degree(Q2,r),s.degree(Q2,s0),s.degree(Q2,y))==(7,5,2)
assert all(s.degree(v,t)==5 for v in (F1,G1))

def mpoly(z,ctx):
    return ctx.from_dict({kk:int(v) for kk,v in s.Poly(z,r,s0,y,t).terms()})
ctx=flint.fmpz_mpoly_ctx.get(('r','s','x','t'),'lex')
A,B,XX,SS=(mpoly(z,ctx) for z in (F1,G1,Q2,P2))
vr,vs,vx,vt=ctx.gens()
Q0m=6*vr**2-15*vr+10
C0=A.resultant(B,'t')
cc,Ft=C0.factor()
small={str(f0):e for f0,e in Ft if f0.degrees()[0]<3}
assert small=={'r':20,'r - 1':10,'6*r^2 - 15*r + 10':10}
g,e=next((f0,e) for f0,e in Ft if f0.degrees()[0]>=3)
assert e==1 and g.degrees()==(30,20,15,0)
assert C0==ctx.constant(cc)*g*vr**20*(vr-1)**10*Q0m**10

Xres=XX.resultant(g,'x')
assert Xres.degrees()==(165,115,0,0)
cc,fx=Xres.factor()
assert len(fx)==1 and fx[0][1]==1
Rres=SS.resultant(fx[0][0],'s')
cc,fr=Rres.factor()
R228=next(v for v,e in fr if v.degrees()[0]==228 and e==1)
R12=next(v for v,e in fr if v.degrees()[0]==12 and e==5)
H12=(139968*vr**12-1662120*vr**11+8906112*vr**10-28390446*vr**9+59742522*vr**8
     -87019311*vr**7+89454232*vr**6-65008265*vr**5+33055699*vr**4
     -11608715*vr**3+2835575*vr*vr-500250*vr+55000)
assert R12==H12
assert Rres==ctx.constant(cc)*R228*H12**5*(2*vr-3)**25*(6*vr-5)**30*(
       9*vr*vr-23*vr+15)**25*(3*vr*vr-2*vr-2)**30*(vr-1)**52*vr**90
dg=hashlib.sha256(''.join(f'{key[0]}:{value}\n' for key,value in R228.terms()).encode()).hexdigest()
assert dg=='7b5cd02e341ea3f4348ad940af77bacff8465bafdc9bce0070f3f24c44cb9893'
print("true regular repeat projection: R228, H12, two admissible linear factors and the stated quadratic")
