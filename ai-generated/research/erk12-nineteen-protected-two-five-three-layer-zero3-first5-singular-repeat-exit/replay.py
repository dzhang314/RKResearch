#!/usr/bin/env python3
"""Exact original singular repeat (3/2,2) through clean10 and scale."""
import sympy as s
X,y,W=s.symbols('X y W')
r,s0=s.Rational(3,2),s.Rational(2)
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
assert f(W7-R(27,960))==0
mat8=mat(c,d).col_join(s.Matrix([[x*x*dd-R(5,2)*x**4 for x,dd in zip(c,d)]]))
assert mat8.det()!=0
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


assert f(gT.subs(y,2)-(W-R(1,60)))==0
assert gS.subs(y,2)==0
sp=D.subs(X,s0)*H3(s0)
lp=R(1,60)-Wraw.subs(X,s0)+D.subs(X,s0)*GW.subs(X,s0)
assert sp==lp==R(1,4)
mix=f(sp*gL+lp*gT)
assert f(lin(gS,mix)-y*y*(y-2)*(y-1)**2*(2*y-3)*(14*y-27)/384)==0
x=R(27,14)
assert f(s.diff(gS,W).subs(y,x))!=0
Wx=f((gS.subs(W,0)/(-s.diff(gS,W))).subs(y,x))/vv[4]
assert Wx==R(282123,134456)

t=s.symbols('t')
D5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
wr=vv[6]/vv[4]
assert wr==R(27,8)
dre=r*D5(r*t)-wr*D5(t)
dco=(r-1)*wr
def probe(z,v0):
    p=s.Poly(dco*(z*D5(z*t)-v0*D5(t))-(z-1)*v0*dre,t)
    return p.clear_denoms(convert=True)[1].primitive()[1]
P,Q=probe(s0,R(2)),probe(x,Wx)
assert P.as_expr()==6237*t**5-7425*t**4+3240*t**3-648*t*t+60*t-2
assert Q.as_expr()==2838726*t**5-3488265*t**4+1574640*t**3-326592*t*t+31320*t-1070
assert s.gcd(P,Q).as_expr()==1
print("actual singular r=3/2, s=2: clean10=27/14, two exact marker quintics gcd 1")
