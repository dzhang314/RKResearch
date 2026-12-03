#!/usr/bin/env python3
"""Exact original nonsilent zero-old3 clean10 singular-scale obstruction."""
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


import flint

V=6*r**3+6*r*r*s0-11*r*r-15*r*s0+5*r+10*s0
U=4*r**3-6*r*r*s0-9*r*r+15*r*s0+5*r-10*s0
assert f(Y0-V/(10*(r-1)**2))==0
assert f(Y0-r+U/(10*(r-1)**2))==0
assert f(Y0.subs(s0,1-r)-1)==0
P8=next(g for g,e in s.factor_list(s.fraction(J0)[0])[1] if s.degree(g,r)==8)
assert f(J0+(r+s0-1)*U*V*V*P8/(6000000*(r-1)**12))==0
H12=(139968*r**12-1662120*r**11+8906112*r**10-28390446*r**9+59742522*r**8
     -87019311*r**7+89454232*r**6-65008265*r**5+33055699*r**4
     -11608715*r**3+2835575*r*r-500250*r+55000)
assert f(s.resultant(P2,P8,s0)+r*r*(r-1)**2*(2*r-3)*(6*r-5)*(9*r*r-23*r+15)*H12)==0
for rr,zz in [(R(3,2),R(2)),(R(5,6),R(0))]:
    assert f(s.Poly(s.gcd(P2.subs(r,rr),P8.subs(r,rr)),s0).monic().as_expr()-(s0-zz))==0

b2,c8=s.Poly(P2,s0),s.Poly(P8,s0)
sub1=f(b2.LC()*P8-c8.LC()*P2)
assert s.degree(sub1,s0)==1

p=181
mod=flint.nmod_poly(list(map(int,reversed(s.Poly(H12,r).all_coeffs()))),p)
fs=mod.factor()[1]
assert mod.degree()==12 and len(fs)==1 and fs[0][0].degree()==12 and fs[0][1]==1
ctx=flint.fq_default_ctx(
 modulus=flint.fmpz_mod_poly_ctx(p)(list(map(int,mod.coeffs()))),
 var='R',fq_type='FQ_NMOD',check_modulus=False)
Fp=flint.fq_default_poly_ctx(ctx)
rr=ctx.gen()

def ev(f0,**vals):
    ns,ds=s.fraction(s.cancel(f0))
    vs=(r,s0,y,W,X)
    def eval_poly(p0):
        acc=ctx.zero()
        for powers,c0 in s.Poly(p0,*vs).terms():
            n0,d0=s.fraction(c0)
            v0=ctx(int(n0)%p)/ctx(int(d0)%p)
            for j,k in enumerate(powers):
                if k:
                    v0*=vals[str(vs[j])]**k
            acc+=v0
        return acc
    dn=eval_poly(ds)
    assert not dn.is_zero()
    return eval_poly(ns)/dn

assert not ev(s.Poly(sub1,s0).nth(1),r=rr).is_zero()
zz=ev(-s.Poly(sub1,s0).nth(0)/s.Poly(sub1,s0).nth(1),r=rr)
assert ev(P2,r=rr,s0=zz).is_zero()
assert ev(P8,r=rr,s0=zz).is_zero()
xx=ev(Y0,r=rr,s0=zz)
cfg0=dict(r=rr,s0=zz)
cfgs=dict(r=rr,s0=zz,y=zz)
cfgx=dict(r=rr,s0=zz,y=xx)
gS9=ev(s.diff(gS,W),**cfgs)
assert not gS9.is_zero()
ws=-ev(gS.subs(W,0),**cfgs)/gS9
sp=ev(D.subs(X,s0)*H3(s0),**cfg0)
lp=ws-ev(Wraw.subs(X,s0)-D.subs(X,s0)*GW.subs(X,s0),**cfg0)
m0=sp*ev(gL.subs(W,0),**cfgx)+lp*ev(gT.subs(W,0),**cfgx)
m1=sp*ev(s.diff(gL,W),**cfgx)+lp*ev(s.diff(gT,W),**cfgx)
assert not m1.is_zero()
wx=-m0/m1

wr=rr**3*(6*rr*rr-15*rr+10)
T0=Fp.gen()
D5=lambda z:132*z**5-330*z**4+300*z**3-120*z*z+20*z-1
rd=rr*D5(rr*T0)-wr*D5(T0)
base=(rr-1)*wr
assert not base.is_zero()
def probe(z,w):
    return base*(z*D5(z*T0)-w*D5(T0))-w*(z-1)*rd
f0,g0=probe(zz,120*ws),probe(xx,120*wx)
assert f0.degree()==g0.degree()==5 and f0.gcd(g0).degree()==0
print("singular clean10: H12 degree preserved, true subresultant and Wx units, t-degrees 5/5 gcd1 mod181")
