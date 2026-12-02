#!/usr/bin/env python3
"""Literal eight original rows in the real quadratic field Q(sqrt(2))."""
from fractions import Fraction

class K:
    def __init__(self,a=0,b=0):
        if isinstance(a,K): self.a,self.b=a.a,a.b
        else: self.a,self.b=Fraction(a),Fraction(b)
    def __add__(x,y):
        y=K(y)
        return K(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):return K(-x.a,-x.b)
    def __sub__(x,y):return x+-K(y)
    def __rsub__(x,y):return K(y)+-x
    def __mul__(x,y):
        y=K(y)
        return K(x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a)
    __rmul__=__mul__
    def __truediv__(x,y):
        y=K(y);d=y.a*y.a-2*y.b*y.b
        assert d!=0
        return x*K(y.a/d,-y.b/d)
    def __rtruediv__(x,y):return K(y)/x
    def __pow__(x,n):
        assert n>=0
        y=K(1)
        for _ in range(n):y=y*x
        return y
    def __eq__(x,y):
        if not isinstance(y,(K,int,Fraction)):return NotImplemented
        y=K(y)
        return (x.a,x.b)==(y.a,y.b)
    def __bool__(x):return x!=0
    def __repr__(x):return str(x.a) if not x.b else "%s+(%s)sqrt2"%(x.a,x.b)

O,I=K(),K(1)
def poly(a):
    a=[K(t)for t in a]
    while len(a)>1 and a[-1]==0:a.pop()
    return a
def plus(a,b):
    return poly([(a[i]if i<len(a) else O)+(b[i]if i<len(b)else O)for i in range(max(len(a),len(b)))])
def sc(a,b):return poly([v*b for v in a])
def mul(a,b):
    c=[O]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=c[i+j]+x*y
    return poly(c)
def hull(xs):
    p=[I]
    for x in xs:p=mul(p,[-x,I])
    return p
def ev(a,y):
    s=O
    for u in a[::-1]:s=s*y+u
    return s
def J(a):return [O,*[x/(i+1)for i,x in enumerate(a)]]
def at(a,i):return a[i] if i<len(a) else O
def Jv(f,y):return ev(J(f),y)
def mon(j):return [O]*j+[I]
def fit(xs,ys):
    a=[O]
    for i,(x,y) in enumerate(zip(xs,ys)):
        v=hull([u for j,u in enumerate(xs)if j!=i])
        a=plus(a,sc(v,y/ev(v,x)))
    return a
def sol(A,v):
    A=[[*row,x]for row,x in zip(A,v)]
    n=len(A)
    assert all(len(row)==n+1 for row in A)
    for j in range(n):
        i=next(i for i in range(j,n)if A[i][j]!=0)
        A[i],A[j]=A[j],A[i]
        a=A[j][j]
        A[j]=[b/a for b in A[j]]
        for i in range(n):
            if i!=j:
                a=A[i][j];A[i]=[b-a*c for b,c in zip(A[i],A[j])]
    return [r[-1]for r in A]
def dot(a,b):
    assert len(a)==len(b)
    return sum((x*y for x,y in zip(a,b)),O)
def pw(xs,n):return [[x**j for x in xs]for j in range(n+1)]
def E0(f):return 6*((ev(f,O)+ev(f,I))/2-Jv(f,I))

r=I/2
u=-I/2
v=-I
w=K(0,1)
z=-w/4
eta=I/4
assert 1<Fraction(7,5)<Fraction(3,2) and Fraction(7,5)**2<2<Fraction(3,2)**2
assert -I/2!=z and z!=O and z!=w and w*w==2
Y=[O,I]
phi=[2*I,I]
proper=[r,u,I,v,z]
assert all(x!=y for i,x in enumerate([O,*proper,w])for y in [O,*proper,w][:i])
h_r=r**3/(36*(r-1))
kap=h_r*(r-w)/(r*ev(phi,r))
assert kap!=0
p=poly([0,kap])
h=lambda y:ev(p,y)*ev(phi,y)/(y-w)
hr,hu,ht,hv,hz=h(r),h(u),2*h(I),h(v),h(z)
assert h_r==hr and all([hr,hu,ht,hv,hz])
l0=3*(r-1)*(r-2)
l1=6*(1-r)*(1-u)-u**3*(2*r-u)/(12*hu)
L=fit([r,u],[l0*ev(phi,r),l1*ev(phi,u)])
assert l0!=l1 and all(ev(phi,y)!=0 for y in [*proper,w])
ell=lambda y:ev(L,y)/ev(phi,y)
M4=hull([O,I,r,u]); M5=hull([O,I,r,u,v]); F6=hull([O,*proper])
assert M5==poly([0,I/4,0,-K(5)/4,0,1])
pts=proper[:3]
P=plus(fit(pts,[-(y-w)*Jv(M4,y)/ev(p,y)for y in pts]),sc(L,-at(M4,3)))
pts=proper[:4]
C=plus(plus(fit(pts,[-(y-w)*Jv(M5,y)/ev(p,y)for y in pts]),sc(P,-at(M5,4))),sc(L,-at(M5,3)))
assert len(P)<=3 and len(C)<=4
def Tn(f):return plus(plus(sc(L,at(f,3)),sc(P,at(f,4))),sc(C,at(f,5)))
def T(f,y):return ev(Tn(f),y)/ev(phi,y)
def aim(f,y,g,h):return Jv(f,y)+g*E0(f)+h*T(f,y)

nodes=[O,I,r,u,I,v,z]
gg=[O,I/6,O,O,-I/6,O,O]
hs=[O,O,hr,hu,ht,hv,hz]
a0=[O]
a1=[I/2,I/2]
a2=sol(pw(nodes[:3],2),[Jv(mon(j),r)for j in range(3)])
a3=sol(pw(nodes[:4],2)+[gg[:4]],[*[Jv(mon(j),u)for j in range(3)],hu])
a4=sol(pw(nodes[:5],3)+[gg[:5]],[*[aim(mon(j),I,-I/6,ht)for j in range(4)],ht-I/12])
a5=sol(pw(nodes[:6],4)+[gg[:6]],[*[aim(mon(j),v,O,hv)for j in range(5)],hv])
a6=sol(pw(nodes,5)+[gg],[*[aim(mon(j),z,O,hz)for j in range(6)],hz])
aa=[a0,a1,a2,a3,a4,a5,a6]
d=sol(pw(nodes,5)+[gg],[*[T(mon(j),w)for j in range(6)],I])
assert all(dot(row,[ev(mon(j),x)for x in nodes[:i+1]])==aim(mon(j),nodes[i],gg[i],hs[i])
           for i,row in enumerate(aa)for j in range(6))
assert all(dot(d,[ev(mon(j),x)for x in nodes])==T(mon(j),w)for j in range(6))
idx=[2,3,4,5,6]
Hrat=fit(proper,[ev(phi,nodes[i])*dot(aa[i],hs[:i+1])/hs[i]for i in idx])
assert len(Hrat)<=3
sw=ev(Hrat,w)/ev(phi,w)-dot(d,hs)
R=fit([O,*proper],[O,*[y/(y-w)for y in proper]])
assert mul([-w,I],R)==plus(Y,sc(F6,-w/ev(F6,w)))
U=fit(proper,[(y-w)*Jv(R,y)/y for y in proper])
assert len(plus(U,sc(Tn(R),kap)))<=3
sig=K(5)/4
assert 5*w*w==8*sig and 5*sig-3*w*w+w*z+2*z*z==0

Yp=[*nodes,w]
weights=[K(i) for i in (1,-2,3,-4,-2,5,-6,0)]
assert len(weights)==8 and weights[-1]==0
G=[b*g for b,g in zip(weights,[*gg,O])]
H=[*[b*h0 for b,h0 in zip(weights,hs)],I]
J3=[x*ell(y)for x,y in zip(H,Yp)]
nrm=at(L,1)-ell(w)*at(phi,1)
assert nrm!=0 and all((q-ell(w)*h0)==nrm*b*ev(p,y) -6*nrm*ev(p,I)*g0
                    for q,h0,b,y,g0 in zip(J3,H,weights,Yp,G))
raw=[[O]*8 for _ in range(8)]
for i,row in enumerate(aa):
    for j,a0 in enumerate(row):raw[i][j]=eta*weights[i]*a0/weights[j]
for j,x in enumerate(d):raw[7][j]=eta*x/weights[j]
raw[7][7]=eta*sw
assert sw!=0
assert all(raw[i][j]==0 for i in range(8)for j in range(i+1,8))
assert weights[1]==weights[4]!=0 and G[1]+G[4]==0 and H[7]==1
act=lambda q:[dot(row,q)/eta for row in raw]
assert act(G)==[h0+g0/2 for h0,g0 in zip(H,G)]
for j in range(6):
    out=act([b*y**j for b,y in zip(weights,Yp)])
    assert out==[b*Jv(mon(j),y)+g0*E0(mon(j))+h0*T(mon(j),y)
                 for b,y,g0,h0 in zip(weights,Yp,G,H)]
assert [x-b*y**4/4-3*g0/2 for x,b,y,g0 in
        zip(act([b*y**3 for b,y in zip(weights,Yp)]),weights,Yp,G)]==J3
for q in [H,J3]:
    vals=act(q)
    nr=fit(proper,[vals[i]*ev(phi,Yp[i])/H[i]for i in idx])
    assert len(nr)<=3
    assert vals==[h0*ev(nr,y)/ev(phi,y)for h0,y in zip(H,Yp)]
    vals=act([(y-w)*x for y,x in zip(Yp,q)])
    nr=fit(proper,[vals[i]*ev(phi,Yp[i])/H[i]for i in idx])
    assert len(nr)<=4
    assert vals==[h0*ev(nr,y)/ev(phi,y)for h0,y in zip(H,Yp)]
print("Actual eight after a true early trap return and later raw helper at sqrt(2), with fifth proper -sqrt(2)/4.")
print("Both independent W10 numerator directions, old distinct signed trap copies, and live raw helper height and self checked.")
print("All 48 original scalar and 32 direct/shifted marked outputs PASS; scalar attachment, ninth and method order remain open.")
