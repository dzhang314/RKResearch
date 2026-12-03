#!/usr/bin/env python3
"""Exact true clean9 repeat after physical zero old3, including nonsilent."""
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
assert f(W7-r**3*(6*r*r-15*r+10)/120)==0
mat8=mat(c,d).col_join(s.Matrix([[x*x*dd-R(5,2)*x**4 for x,dd in zip(c,d)]]))
assert f(mat8.det()-r**4*(r-1)**2*(2*r-1)/256)==0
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

P1=-30*r**3*y+30*r**3+24*r*r*y*y+39*r*r*y-63*r*r-48*r*y*y+14*r*y+35*r+24*y*y-25*y
P2=-18*r**3*y+18*r**3+6*r*r*y*y+29*r*r*y-33*r*r-4*r*y*y-14*r*y+15*r-4*y*y+5*y
P3=-18*r**3*y+18*r**3+12*r*r*y*y+21*r*r*y-33*r*r-18*r*y*y+4*r*y+15*r+4*y*y-5*y
Q0=6*r*r-15*r+10
assert f(B-P3)==0
assert f(A.subs(s0,y)+(y-r)*P2)==0
P=f(s.resultant(A,C,s0))
assert f(P-5*(y-r)*(r-1)*P1*P2)==0
assert f(s.resultant(B,P,y)+3600*r**4*(r-1)**9*(2*r-3)*(6*r-5)*Q0**4*(9*r*r-23*r+15))==0
assert s.discriminant(Q0,r)==-15
assert s.discriminant(9*r*r-23*r+15,r)==-11
assert f(s.resultant(B,s.diff(A,s0),y)+36*r*(r-1)**4*Q0**3)==0
for rr,yy in ((R(3,2),R(2)),(R(5,6),R(0))):
    common=s.Poly(s.gcd(B.subs(r,rr),P.subs(r,rr)),y)
    assert f(common.monic().as_expr()-(y-yy))==0
    z={r:rr,y:yy}
    assert f(s.diff(A,s0).subs(z))!=0
    assert f((-A.subs(s0,0)/s.diff(A,s0)).subs(z))==yy

lead=f(s.diff(gS,W).subs(s0,y))
Glead=-6*r*r+4*r*y+11*r-5*y-5
assert f(lead-r*Glead/Q0)==0
assert f(s.resultant(P2,r*Glead,y)+r*r*(r-1)*(2*r-3)*(2*r-1)*(6*r-5)*(9*r*r-23*r+15))==0
assert f(Glead.subs(r,R(3,2))-(y-2))==0
assert f(Glead.subs(r,R(5,6))+5*y/3)==0
assert f(gT.subs({r:R(3,2),s0:2,y:2})-(W-R(1,60)))==0
print("genuine clean9 repeat: only nonrepeat projections (3/2,2,2), (5/6,0,0) violate the premise")
