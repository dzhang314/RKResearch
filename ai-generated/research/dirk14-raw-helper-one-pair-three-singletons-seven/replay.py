#!/usr/bin/env python3
"""Literal seven original rows in the real quadratic field Q(sqrt(61))."""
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
        return K(x.a*y.a+61*x.b*y.b,x.a*y.b+x.b*y.a)
    __rmul__=__mul__
    def __truediv__(x,y):
        y=K(y);d=y.a*y.a-61*y.b*y.b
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
    def __repr__(x):return str(x.a) if not x.b else "%s+(%s)sqrt61"%(x.a,x.b)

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

r=I/3
u=(K(11)-K(0,1))/30
v=(K(11)+K(0,1))/30
w=K(3)/4; eta=I/4
assert 7*7<61<8*8 and 0<Fraction(3,30)<Fraction(4,30)<Fraction(1,3)
assert Fraction(1,3)<Fraction(18,30)<Fraction(19,30)<Fraction(3,4)<1
Xs=[O,I,r,u,v]
g=[O,I/6,O,O,O]
assert all(x!=y for j,x in enumerate([*Xs,w])for y in [*Xs,w][:j])
phi=[I,I]
F=hull(Xs)
assert F==sc(mul(mul(poly([0,-1,1]),poly([-1,3])),poly([1,-11,15])),I/45)
base=poly([0,-1,12,-36,30])
S=poly([I/5,-I/10]);Q0=poly([I/75,-I/25,I/30])
A=[I/15];B=poly([0,-I/30,I/30])
q=J(J(base))
assert J(base)==plus(mul(S,base),sc(F,9))
assert q==plus(mul(A,J(base)),mul(B,base))
assert Q0==plus(mul(A,S),B)
assert all(ev(base,y)!=0 for y in Xs[1:])
hr=r**3/(36*(r-1))
k=hr*(r-w)/(ev(phi,r)*ev(base,r))
p=sc(base,k)
h=lambda y:ev(p,y)*ev(phi,y)/(y-w)
assert h(r)==hr
hu,hv,ht=h(u),h(v),2*h(I)
assert hr and hu and hv and ht
l0=3*(r-1)*(r-2)
l1=6*(1-r)*(1-u)-u**3*(2*r-u)/(12*hu)
L=fit([r,u],[l0*ev(phi,r),l1*ev(phi,u)])
assert l0!=l1
ell=lambda y:ev(L,y)/ev(phi,y)

R=[r,u,v,I];Ms=hull([O,r,u,v])
Rm=fit(R[:3],[Jv(Ms,y)/ev(p,y)for y in R[:3]])
Rf=fit(R,[Jv(F,y)/ev(p,y)for y in R])
assert len(Rm)==2 and len(Rf)==3
assert F==mul(Ms,poly([-1,1]))
P=plus(plus(sc(phi,6*ev(Ms,I)),sc(mul([-w,I],Rm),-1)),sc(L,-at(Ms,3)))
C=plus(plus(sc(mul([-w,I],Rf),-1),sc(P,-at(F,4))),sc(L,-at(F,3)))
assert len(P)<=3 and len(C)<=4
def normT(f,y):return (at(f,3)*ev(L,y)+at(f,4)*ev(P,y)+at(f,5)*ev(C,y))/ev(phi,y)
def aim(f,y,g,h):return Jv(f,y)+g*E0(f)+h*normT(f,y)

A0=[O]
A1=[I/2,I/2]
A2=sol(pw(Xs[:3],2),[Jv(mon(j),r)for j in range(3)])
A3=sol(pw(Xs[:4],2)+[g[:4]],[*[Jv(mon(j),u)for j in range(3)],hu])
A4=sol(pw(Xs,3)+[g],[*[aim(mon(j),v,O,hv)for j in range(4)],hv])
Ad=sol(pw(Xs,3)+[g],[O,O,O,ell(w),I])
xt=[*Xs,I];gt=[*g,-I/6]
At=sol(pw(xt,4)+[gt],[*[aim(mon(j),I,-I/6,ht)for j in range(5)],ht-I/12])
assert all(dot(Aa,[ev(mon(j),x)for x in xx])==aim(mon(j),y,gg,hh)
 for j in range(6)for Aa,y,gg,hh,xx in [
 (A2,r,O,hr,Xs[:3]),(A3,u,O,hu,Xs[:4]),(A4,v,O,hv,Xs),(At,I,-I/6,ht,xt)])
assert all(dot(Ad,[ev(mon(j),x)for x in Xs])==normT(mon(j),w)for j in range(6))
oldh=[O,O,hr,hu,hv]
Fh=fit([r,u,v],[ev(phi,y)*dot(Aa,oldh[:len(Aa)])/hh for Aa,y,hh in [(A2,r,hr),(A3,u,hu),(A4,v,hv)]])
sw=ev(Fh,w)/ev(phi,w)-dot(Ad,oldh)
tap=ht*ev(Fh,I)/ev(phi,I)-dot(At,[*oldh,ht])
assert sw!=0 and tap!=0
W=[*Xs,w,I]
b=poly([1,-2,3,-4,5,0,-2])
H=[O,O,3*hr,-4*hu,5*hv,I,-2*ht]
G=[x*y for x,y in zip(b,[*g,O,-I/6])]
J3=[h0*ell(y) for h0,y in zip(H,W)]
raw=[[O]*7 for _ in range(7)]
for i,Aa in enumerate([A0,A1,A2,A3,A4]):
    for j,aa in enumerate(Aa):raw[i][j]=eta*b[i]*aa/b[j]
for j,aa in enumerate(Ad):raw[5][j]=eta*aa/b[j]
raw[5][5]=eta*sw
for j,aa in zip([0,1,2,3,4,6],At):raw[6][j]=eta*b[6]*aa/b[j]
raw[6][5]=eta*b[6]*tap
assert raw[5][5] and raw[6][5] and b[5]==0
assert all(raw[i][j]==0 for i in range(7)for j in range(i+1,7))
assert b[1]==b[6]!=0 and G[1]+G[6]==0
act=lambda z:[dot(row,z)/eta for row in raw]
assert act(G)==[h+g0/2 for h,g0 in zip(H,G)]
for j in range(6):
    src=[p0*y**j for p0,y in zip(b,W)]
    dest=[p0*Jv(mon(j),y)+g0*E0(mon(j))+h0*normT(mon(j),y)
          for p0,y,g0,h0 in zip(b,W,G,H)]
    assert act(src)==dest
assert [a0-b0*y**4/4-3*g0/2 for a0,b0,y,g0 in
     zip(act([b0*y**3 for b0,y in zip(b,W)]),b,W,G)]==J3
for jj in [H,J3]:
    z=act(jj)
    fp=fit([r,u,v],[z[i]*ev(phi,W[i])/H[i]for i in [2,3,4]])
    assert z==[h0*ev(fp,y)/ev(phi,y)for h0,y in zip(H,W)]
    zt=act([(y-w)*xx for y,xx in zip(W,jj)])
    ft=fit([r,u,v,w],[zt[i]*ev(phi,W[i])/H[i]for i in [2,3,4,5]])
    assert zt==[h0*ev(ft,y)/ev(phi,y)for h0,y in zip(H,W)]
print("Actual seven with earlier helper and two distinct proper quadratic conjugates; both live signed trap weights kept.")
print("Both independent H and adjusted third numerator directions and true raw helper self/outgoing tap verified.")
print("All 42 scalar and 28 direct/shifted original marked physical reads PASS; no scalar attachment or ordinary order claimed.")
