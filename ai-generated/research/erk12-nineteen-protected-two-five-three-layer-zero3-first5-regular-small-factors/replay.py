#!/usr/bin/env python3
"""Exact smaller regular projections of the original zero-old3 repeat."""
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



import flint
HQ=3*r*r-2*r-2
H12=(139968*r**12-1662120*r**11+8906112*r**10-28390446*r**9+59742522*r**8
 -87019311*r**7+89454232*r**6-65008265*r**5+33055699*r**4
 -11608715*r**3+2835575*r*r-500250*r+55000)
P8=next(g for g,e in s.factor_list(s.fraction(J0)[0])[1] if s.degree(g,r)==8)
P2s=s.Poly(P2,s0)
p8=s.Poly(P8,s0)
L1=s.Poly(f(P2s.LC()*P8-p8.LC()*P2),s0)

def exact_linear(x0,ss):
    kx=Q2.subs({r:x0,s0:ss})
    f0=F1.subs({r:x0,s0:ss});g0=G1.subs({r:x0,s0:ss})
    assert s.degree(kx,y)==2
    assert s.gcd(s.Poly(kx,y),s.Poly(s.resultant(f0,g0,t),y)).monic().as_expr()==1
assert f(P2.subs(r,R(3,2))-(s0-2)*(7*s0-9)/2)==0
assert f(P2.subs(r,R(5,6))+s0*(57*s0-55)/18)==0
exact_linear(R(3,2),R(9,7))
exact_linear(R(5,6),R(55,57))
leadP2=s.Poly(P2,s0)
assert s.rem(leadP2.nth(2),HQ,r)==0
assert s.rem(leadP2.nth(1)*(21*r+106)/109+leadP2.nth(0),HQ,r)==0
assert f(s.resultant(P2,P8,s0)+r*r*(r-1)**2*(2*r-3)*(6*r-5)*(9*r*r-23*r+15)*H12)==0
assert s.gcd(leadP2.nth(2),H12)==s.gcd(s.Poly(P8,s0).LC(),H12)==1

def probe_fac(h,pp,tag):
  n=s.degree(h,r)
  mp=flint.nmod_poly(list(map(int,reversed(s.Poly(h,r).all_coeffs()))),pp)
  fac=mp.factor()[1]
  assert mp.degree()==n and len(fac)==1 and fac[0][0].degree()==n and fac[0][1]==1
  ctx=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(pp)(list(map(int,mp.coeffs()))),
        var='R',fq_type='FQ_NMOD',check_modulus=False)
  P=flint.fq_default_poly_ctx(ctx)
  rr=ctx.gen()
  def ev(pol,**vals):
    vi=(r,s0,y,t)
    num,den=s.fraction(s.cancel(pol))
    def pe(e):
      out=ctx.zero()
      for k,c in s.Poly(e,*vi).terms():
        d0,z0=s.fraction(c)
        d=ctx(int(d0)%pp)/ctx(int(z0)%pp)
        for j,i in enumerate(k):
          if i:d*=vals[str(vi[j])]**i
        out+=d
      return out
    d0=pe(den)
    assert not d0.is_zero()
    return pe(num)/d0
  def spec(pol,v,**vals):
    aa=s.Poly(pol,v)
    coef=[ctx.zero()]*(aa.degree()+1)
    for (i,),c0 in aa.terms():coef[i]=ev(c0,**vals)
    return P(coef)
  if tag=='Q':
    assert not ev(leadP2.nth(1),r=rr).is_zero()
    arr=[ev((21*r+106)/109,r=rr)]
  else:
    up=ev(L1.nth(1),r=rr)
    assert not up.is_zero()
    ss=-ev(L1.nth(0),r=rr)/up
    p2=spec(P2,s0,r=rr)
    assert p2.degree()==2
    arr=[ss,-p2[1]/p2[2]-ss]
  def res(a,b):
    d=5
    aa=[a[i] for i in range(d,-1,-1)]
    bb=[b[i] for i in range(d,-1,-1)]
    rows=[[ctx.zero()]*i+v+[ctx.zero()]*(d-1-i) for v in (aa,bb) for i in range(d)]
    v0=ctx.one()
    for i in range(2*d):
      j=next((j for j in range(i,2*d) if not rows[j][i].is_zero()),None)
      if j is None:return ctx.zero()
      if j!=i:
        rows[i],rows[j]=rows[j],rows[i]
        v0=-v0
      a=rows[i][i];v0*=a
      for j in range(i+1,2*d):
        c0=rows[j][i]/a
        for k in range(i+1,2*d):
          rows[j][k]-=c0*rows[i][k]
    return v0
  for index,ss in enumerate(arr):
    assert ev(P2,r=rr,s0=ss).is_zero()
    xx0=ev(Y0,r=rr,s0=ss)
    px=spec(Q2,y,r=rr,s0=ss)
    pa=spec(F1,t,r=rr,s0=ss)
    assert px.degree()==2 and pa.degree()==5
    xx=P.gen()
    L=[]
    for j in range(16):
      xj=ctx(j)
      f0=spec(G1,t,r=rr,s0=ss,y=xj)
      f1=res(pa,f0)
      L.append(f1)
    out=P([0])
    for j in range(16):
      b0=P([1])
      for k in range(16):
        if k!=j:b0*=((xx-ctx(k))/ctx(j-k))
      out+=L[j]*b0
    assert out.degree()==15
    if tag=='H12' and index==0:
        assert ev(P8,r=rr,s0=ss).is_zero()
        assert all(not (xx0-z).is_zero() for z in [ctx.zero(),ctx.one(),rr,ss])
        px,d0=divmod(px,xx-xx0)
        assert d0.is_zero() and px.degree()==1
    assert px.gcd(out).degree()==0
probe_fac(HQ,61,'Q')
probe_fac(H12,181,'H12')
print("actual smaller regular fibres: 3/2 and 5/6 exact; degree-2 mod61; H12 both finite s mod181 after actual x0 removal")
