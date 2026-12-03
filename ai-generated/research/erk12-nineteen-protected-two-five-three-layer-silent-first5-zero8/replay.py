#!/usr/bin/env python3
"""Exact corrected-silent first5 nonzero-old3 literal chronology."""
import sympy as s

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

W,y=s.symbols('W y')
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

cs=[R(0),a,b,R(1),R(1),q,q,R(0)]
ds=[0,D(a),D(b),D(1),0,D(q),0,D(0)]
rows=[[],[a],[b-m1(b)/a,m1(b)/a],[1-u4-v4,u4,v4],pool(cs[:4],ms(R(1),0))]
cs0=cs[:4]
n6=pool(cs0,ms(q,D(q)))
k6=F((sum(n6[i]*D(v) for i,v in enumerate(cs0) if i>0)-ell*(q-a)*D(q))/D1)
rows.append(n6[:3]+[n6[3]-k6,k6])
mm=ms(q,R(0))
mm = [m+R(27,512)-(old0 if k==0 else 0) for k,m in enumerate(mm)]
n7=pool([a,b,1,q],mm)
rows.append([old0]+n7[:3]+[-R(27,512),n7[3]])
mm=ms(R(0),D0)
S=s.Poly((X-1)*(X-q)*D(X),X)
al0=F((sum(S.nth(i)*mm[i] for i in range(4))-D0*(zz.subs(X,0)-(1+q)*T.subs(X,0)-q*ell*a))/(q*D0))
zmm=mm.copy();zmm[0]-=al0
n8=pool([a,b,1,q],zmm)
F1=C(sum(t*D(v) for t,v in zip(n8,[a,b,1,q]))+ell*a*D0)
F2=C(sum(t*v*D(v) for t,v in zip(n8,[a,b,1,q]))-D0*T.subs(X,0))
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
cm=[y**(k+1)/(k+1)+(W if k==4 else 0) for k in range(5)]
al=pool(nodes,cm)
Gw=s.interpolate([(R(0),vv[7]/D(0)),(R(1),(vv[3]-vv[4])/D(1)),
               (q,(vv[5]-vv[6])/D(q))],X)
a_dir,b_dir=al[1]*ds[1],al[2]*ds[2]
H3=lambda z:z*(z-1)*(z-q)
gS=F(J(H,y)+(S.subs(X,y)-sum(nodes))*W)
gT=F((T6-12*L+D2*S).subs(X,y)*W-((1+q)*D2*W+H3(a)*a_dir+H3(b)*b_dir))
gL=F(Lw.subs(X,y)*W - sum(t*v for t,v in zip(al,[0,vv[1],vv[2],vv[4],vv[6]]))
      -D2*s.Poly(Gw,X).nth(2)*W+a_dir*Gw.subs(X,a)+b_dir*Gw.subs(X,b))
def lr(f,g):
    return F(f.subs(W,0)*s.diff(g,W)-g.subs(W,0)*s.diff(f,W))

cut=y*y*(y-1)*(4*y-3)
s_gate=40*y**3-32*y*y+5*y-9
t_gate=643*y*y-525*y-54
assert F(lr(gS,gT)+a*a*cut*s_gate/(1088*h(a)))==0
assert F(lr(gT,gL)-a*a*cut*t_gate/(5440*(7*a-3)))==0
assert s.gcd(s_gate,t_gate)==1
print("all actual rows through raw8=0; clean9 genuine cubic/quadratic gcd 1")
