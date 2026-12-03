#!/usr/bin/env python3
"""Exact original corrected-silent nonzero-old3/raw8 clean9/clean10 transfer."""
import sympy as s
import flint

X, a, b, z = s.symbols("X a b z")
R = s.Rational
F = s.factor
h = lambda x: 10*x*x-12*x+3
L = -a*a/(2*h(a))
D = lambda x: L*h(x)
m1 = lambda x: D(x)+s.sympify(x)**2/2
rho_b = (a*m1(b)-b**3/3)/D(b)
rho = 2*X/3+(rho_b-2*b/3)*(X-a)/(b-a)
ell = -a*m1(b)/(2*(b-a)*D(b))
m2 = lambda x: x**3/3+rho.subs(X,x)*D(x)
u = (b*m1(X)-m2(X))/(a*(b-a))
v = (m2(X)-a*m1(X))/(b*(b-a))
G = (340*a*a*b*b-240*a*a*b+45*a*a-240*a*b*b+174*a*b-36*a
     +45*b*b-36*b+9)
M4 = 2*G*z-3*(10*a*b-3)*(4*a*b-a-b)
G4 = u*D(a)+v*D(b)-ell*(X-a)*D(X)
assert F(G4-a*(a-X)*(b-X)*M4.subs(z,X)/(4*b*h(a)**2*h(b)))==0
K = (X-a)*(X-b)*(X-z)
J = lambda f, x: s.integrate(f,(X,0,x))
K5 = 9-12*(a+b+z)+18*(a*b+a*z+b*z)-32*a*b*z
assert F(36*(J(K,1)-K.subs(X,0)/9)-K5)==0
assert F(2*G*K5-s.diff(K5,z)*M4-6*h(a)*h(b)*(14*a*b-6*a-6*b+3))==0
bb = 3*(2*a-1)/(2*(7*a-3))
assert F(G.subs(b,bb)-9*h(a)**2/(4*(7*a-3)**2))==0
assert F(M4.subs({b:bb,z:1}))==0
q = R(3,4)
D1 = D(1)
K = K.subs(z,1)
old0 = F((J(D(X),q)+27*D1/512)/D(0))
assert old0==R(57,512)
assert F((J(K,q)-old0*K.subs(X,0)).subs(b,bb)+9*h(a)/(1024*(7*a-3)))==0

rho, ell, u, v = [F(f.subs(b,bb)) for f in (rho,ell,u,v)]
b = bb
m2 = lambda x: s.sympify(x)**3/3+rho.subs(X,x)*D(x)
u4,v4 = u.subs(X,1),v.subs(X,1)
B = F(s.interpolate([(a,a*a/2),(b,F((a*a*m1(b)-b**4/4)/D(b))),
                   (1,F((u4*a**3+v4*b**3-R(1,4))/D1))],X))
T = F(s.interpolate([(a,0),(b,F(m1(b)*D(a)/D(b))),
                   (1,F((u4*a*D(a)+v4*b*D(b))/D1))],X))
m3 = X**4/4+B*D(X)
zero = X-(m3-(a+b+1)*m2(X)+(a*b+a+b)*m1(X))/(a*b)
R6 = F(L*(10*m3-22*m2(X)+15*m1(X)-3*X)+D(0)*zero-D(X)*(T-ell*(X-a)))
H = (a-X)*(4*X-3)*(14*a*X-6*X-6*a+3)
assert F(R6-a*(X-1)*H/(8*(2*a-1)*h(a)))==0

assert F(J(X*(X-1)*D(X),X)-L*X**2*(X-1)**2*(4*X-3)/2)==0
V = s.interpolate([(x,x*x*(x-1)/(2*h(x))) for x in (a,b)],X)
assert F(X**2*(X-1)/2-h(X)*V+H/(4*h(a)))==0
K = (X-a)*(X-b)*(X-1)
assert F(-J(X*K,1)+h(a)/(120*(7*a-3)))==0

W,y,r,k=s.symbols('W y r k')
C=s.cancel
D0,D1,Dq,D2=D(0),D(1),D(q),10*L
zz=F(T-L*(22*B-15*rho+3)+(X-1)*(4*X-3)*V)

def act(row, labels, val, k=0):
    return C(sum(z * val(c,j) for j,(z,c) in enumerate(zip(row,labels))))

def pool(nodes, mm):
    ar=[]
    x=s.Dummy()
    for j in nodes:
        card=s.Poly(s.prod((x-i)/(j-i) for i in nodes if i!=j),x)
        ar.append(C(sum(card.nth(k)*f for k,f in enumerate(mm))))
    return ar
def ms(x,d):
    return [x,x*x/2+d,x**3/3+rho.subs(X,x)*d,x**4/4+B.subs(X,x)*d]

cs=[R(0),a,b,R(1),R(1),q,q,r]
ds=[0,D(a),D(b),D(1),0,D(q),0,D(r)]
rows=[[],[a],[b-m1(b)/a,m1(b)/a],[1-u4-v4,u4,v4],pool(cs[:4],ms(R(1),0))]
cs0=cs[:4]
n6=pool(cs0,ms(q,D(q)))
k6=F((sum(n6[i]*D(v) for i,v in enumerate(cs0) if i>0)-ell*(q-a)*D(q))/D1)
rows.append(n6[:3]+[n6[3]-k6,k6])
mm=ms(q,R(0))
mm = [m+R(27,512)-(old0 if k==0 else 0) for k,m in enumerate(mm)]
n7=pool([a,b,1,q],mm)
rows.append([old0]+n7[:3]+[-R(27,512),n7[3]])
mm=ms(r,D(r))
S=s.Poly((X-1)*(X-q)*D(X),X)
al0=F((sum(S.nth(i)*mm[i] for i in range(4))+D2*r**5/5-D(r)*(zz.subs(X,r)-(1+q)*T.subs(X,r)+q*ell*(r-a)))/(q*D0))
zmm=mm.copy();zmm[0]-=al0
n8=pool([a,b,1,q],zmm)
F1=C(sum(t*D(v) for t,v in zip(n8,[a,b,1,q]))-ell*(r-a)*D(r))
F2=C(sum(t*v*D(v) for t,v in zip(n8,[a,b,1,q]))-D(r)*T.subs(X,r))
kq=F((F1-F2)/((1-q)*Dq))
kp=F((F1-Dq*kq)/D1)
rows.append([al0,n8[0],n8[1],n8[2]-kp,kp,n8[3]-kq,kq])
for i,row in enumerate(rows):
    if not i: continue
    chk = [C(act(row,cs[:i],lambda c,j:c**k)-mm) for k,mm in enumerate(ms(cs[i],ds[i]))]
    if any(t!=0 for t in chk): print('miss at',i+1,chk,flush=True)
    assert all(t==0 for t in chk)
    assert C(act(row,cs[:i],lambda c,j:ds[j])-ell*(cs[i]-a)*ds[i])==0
    assert C(act(row,cs[:i],lambda c,j:c*ds[j])-T.subs(X,cs[i])*ds[i])==0
    assert C(act(row,cs[:i],lambda c,j:c*c*ds[j]-D2*c**4)
             +D2*cs[i]**5/5-zz.subs(X,cs[i])*ds[i])==0

vv=[F(act(row,cs[:i],lambda z,j:z**4)-cs[i]**5/5) for i,row in enumerate(rows)]
sv=[F(act(row,cs[:i],lambda z,j:z**5)-cs[i]**6/6) for i,row in enumerate(rows)]
tv=[F(act(row,cs[:i],lambda z,j:z**3*ds[j])+12*L*vv[i]-D2*sv[i]) for i,row in enumerate(rows)]
av=[F(act(row,cs[:i],lambda z,j:vv[j])) for i,row in enumerate(rows)]
S,T6,Lw=[F(s.interpolate([(cs[i],arr[i]/vv[i]) for i in [4,6]],X)) for arr in [sv,tv,av]]

nodes=[R(0),a,b,R(1),q]
H=s.prod(X-z for z in nodes)
cm=[y**(j+1)/(j+1)+(W if j==4 else 0)-k*r**j for j in range(5)]
al=pool(nodes,cm)
Gw=s.interpolate([(R(0),0),(R(1),(vv[3]-vv[4])/D(1)),
               (q,(vv[5]-vv[6])/D(q))],X)
a_dir,b_dir=al[1]*ds[1],al[2]*ds[2]
H3=lambda z:z*(z-1)*(z-q)
gS=F(J(H,y)+(S.subs(X,y)-sum(nodes))*W-k*H.subs(X,r))
gT=F((T6-12*L+D2*S).subs(X,y)*W-((1+q)*D2*W+H3(a)*a_dir+H3(b)*b_dir+k*D(r)*H3(r)))
gL=F(Lw.subs(X,y)*W - sum(t*v for t,v in zip(al,[0,vv[1],vv[2],vv[4],vv[6]]))
      -D2*s.Poly(Gw,X).nth(2)*W+a_dir*Gw.subs(X,a)+b_dir*Gw.subs(X,b)-k*(vv[7]-D(r)*Gw.subs(X,r)))
def lr(f,g):
    return F(f.subs(W,0)*s.diff(g,W)-g.subs(W,0)*s.diff(f,W))


verify=lambda value: F(value)==0
assert verify(vv[6]/vv[4]-R(459,512))
hp=lambda x:(x-1)*(x-q)
gZ=F(D2*W-a_dir*hp(a)-b_dir*hp(b)-k*D(r)*hp(r))
def pad(f,g,h):
    return F(s.Matrix([[s.diff(u,W),s.diff(u,k),u.subs({W:0,k:0})]
                       for u in (f,g,h)]).det(method='domain-ge'))
cut=y*y*(y-1)*(4*y-3)
rhull=(r-a)*(r-1)*(4*r-3)*(14*a*r-6*a-6*r+3)
dy=73*y*y-107*y+36
sy=40*y**3-32*y*y+5*y-9
P9=3*sy-8*r*dy
H0=116*r*r-103*r-9
assert s.gcd(sy,dy)==1
assert verify(P9.subs(r,y)+(4*y-3)*H0.subs(r,y))
new=pad(gS,gT,gZ)
assert verify(new+a**3*cut*rhull*P9/(26112*(2*a-1)*h(a)**2))
old=F(pad(gS,gT,gL)/(cut*rhull))
assert verify(old.subs(r,3*sy/(8*dy))
    +a*a*(4*y-3)*H0.subs(r,y)*sy/(69632*(7*a-3)*h(a)*dy))
print("paid four clean9 residuals: true clean9 repeats raw8 on H0",flush=True)

cS,cT=(F(g.subs({y:r,W:0,k:0})) for g in (gS,gT))
wS,kS,wT,kT=[F(s.diff(g,z).subs(y,r)) for g,z in [(gS,W),(gS,k),(gT,W),(gT,k)]]
pivot=F(wS*kT-kS*wT)
assert verify(pivot+a*a*r*rhull*(10*r-27)/(136*h(a)**2))
assert s.gcd(10*r-27,H0)==1
Wp=vv[4]
Wcurve=-17*r*r*(200*r**4-708*r**3+945*r*r-570*r+135)/(2*(10*r-27))
assert verify((-cS*kT+cT*kS)/(pivot*Wp)-Wcurve)
wr=221*(242185*r+169947)/90531968
assert F(s.rem(s.fraction(F(Wcurve-wr))[0],H0,r))==0
Wbar=F(wr*Wp)

# Literal clean10: k is now the total tap to raw8/clean9; u is the actual raw tap.
u=s.symbols('u')
kraw=(D2*W-a_dir*hp(a)-b_dir*hp(b))/(D(r)*hp(r))
tot=F(-gS.subs(k,0)/s.diff(gS,k))
T0=gT+k*D(r)*H3(r)-u*D(r)*H3(r)
lraw=vv[7]-D(r)*Gw.subs(X,r)
L0=gL+k*lraw-u*lraw-(k-u)*Wbar
gt=F(T0.subs(u,kraw).subs(k,tot))
gl=F(L0.subs(u,kraw).subs(k,tot))
hull=X*(X-R(1,2))*(X-1)*(X-q)*(X-r)
wx_lead=20*y-3-68*r
wmodel=F(-8160*J(hull,y)/wx_lead)
assert verify(gt-a*(wx_lead*W/Wp+8160*J(hull,y))/(8160*(2*a-1)))
Knew=(24360*r*y**3-691186*r*y*y+592412*r*y+20358*r
                    +592880*y**3-487591*y*y-48708*y-2997)
det=F(gt.subs(W,0)*s.diff(gl,W)-gl.subs(W,0)*s.diff(gt,W))
diff=F(det-a*cut*Knew/(22244160*(2*a-1)))
assert s.rem(s.fraction(diff)[0],H0,r)==0
G4=26726680*y**4-45965205*y**3+16339997*y*y+2979873*y+73143
H_y=H0.subs(r,y)
assert verify(s.resultant(H0,Knew,r)-13630*H_y*G4)
assert s.rem(Knew.subs(r,y),H_y,y)==0
rev=s.rem(Knew.subs(r,R(103,116)-y),H_y,y)
assert verify(rev-(213189435*y-94246695)/3364)
assert s.gcd(rev,H_y)==1

def modrat(f):
    num,den=s.fraction(C(f))
    assert s.degree(s.gcd(den,G4),y)==0
    return s.rem(num*s.invert(den,G4,y),G4,y)
Kr=s.Poly(Knew,r)
rr=modrat(-Kr.nth(0)/Kr.nth(1))
assert s.rem(H0.subs(r,rr),G4,y)==0
assert s.degree(s.gcd(wx_lead.subs(r,rr),G4),y)==0
Wr=modrat(wr.subs(r,rr))
Wx=modrat(wmodel.subs(r,rr))

# Same quartic-fibre r as the previously published old3-zero mixed gate.
Kold=(30840906196*r*y**3-21896778915*r*y*y-5604424954*r*y-261704331*r
                          -30460392324*y**3+22331176983*y*y+4911276690*y+236974815)
Kl=s.Poly(Kold,r)
assert s.rem(rr-modrat(-Kl.nth(0)/Kl.nth(1)),G4,y)==0

# Independently reconstruct the normalized original free-scale marker.
t=s.symbols('t')
Wq=R(459,512)
D5=lambda z:132*z**5-330*z**4+300*z**3-120*z*z+20*z-1
base=(q-1)*Wq
qread=q*D5(t*q)-Wq*D5(t)
ms=[]
for x,w in [(rr,Wr),(y,Wx)]:
    f=base*(x*D5(t*x)-w*D5(t))-w*(x-1)*qread
    z=s.Poly(sum(modrat(v)*t**e[0] for e,v in s.Poly(f,t).terms()),t,y)
    num=z.clear_denoms(convert=True)[1].primitive()[1]
    assert num.degree(t)==5 and num.degree(y)<4
    ms.append(num)
p=19
ff=flint.nmod_poly(list(map(int,reversed(s.Poly(G4,y).all_coeffs()))),p)
_,fs=ff.factor()
assert ff.degree()==4 and len(fs)==1 and fs[0][0].degree()==4 and fs[0][1]==1
kf=flint.fq_default_ctx(
 modulus=flint.fmpz_mod_poly_ctx(p)(list(map(int,ff.coeffs()))),
 var="X",fq_type="FQ_NMOD",check_modulus=False)
fp=flint.fq_default_poly_ctx(kf)
tt=[]
for pol in ms:
    coeffs=[kf.zero()]*6
    for (i,j),z in pol.terms(): coeffs[i]+=kf(int(z)%p)*kf.gen()**j
    tt.append(fp(coeffs))
assert tt[0].degree()==tt[1].degree()==5 and tt[0].gcd(tt[1]).degree()==0
print("actual separate raw/clean taps: same quartic fibre; exact two quintics coprime mod19",flush=True)
