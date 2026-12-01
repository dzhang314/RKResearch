"""Exact first-clean dirty-zero fibre and independent literal rooted sample."""
from sympy import QQ, Matrix
from sympy.polys.fields import field
from functools import lru_cache
from math import prod

def make_arithmetic(o):
    z=o-o
    def add(p,q,s=o):
        n=max(len(p),len(q))
        return [a+s*b for a,b in zip(p+[z]*(n-len(p)),q+[z]*(n-len(q)))]
    def scale(p,s):return [s*a for a in p]
    def mul(p,q):
        r=[z]*(len(p)+len(q)-1)
        for i,a in enumerate(p):
            for j,b in enumerate(q):r[i+j]+=a*b
        return r
    def nodal(xs):
        p=[o]
        for x in xs:p=mul(p,[-x,o])
        return p
    def at(p,x):
        s=z
        for a in reversed(p):s=s*x+a
        return s
    def I(p,x):return sum((a*x**(i+1)/(i+1)for i,a in enumerate(p)),z)
    def dot(p,q):return sum((a*b for a,b in zip(p,q)),z)
    def cards(xs):
        ps=[nodal(xs[:i]+xs[i+1:])for i in range(len(xs))]
        return [scale(p,o/at(p,x))for p,x in zip(ps,xs)]
    def interp(xs,ys):
        r=[z]*len(xs)
        for p,y in zip(cards(xs),ys):r=add(r,scale(p,y))
        return r
    return z,add,scale,mul,nodal,at,I,dot,cards,interp

def make(j,o,theta=None):
    z,add,scale,mul,N,at,I,dot,cards,interp=make_arithmetic(o)
    a=o/2
    c=[z,a,z,o,o]
    d=[z,-o/8,j/2,o/4,z]
    L=[[],[a],[-j,j],[-a-o/(2*j),3*o/2,o/(2*j)],[o/6-o/(12*j),2*o/3,o/(12*j),o/6]]
    Q=interp(c[1:4],d[1:4])
    def actual():
        return ([dot(r,[x*x for x in c])-x**3/3 for r,x in zip(L,c)],
                [dot(r,d)for r in L],
                [dot(r,[x**3 for x in c])-x**4/4 for r,x in zip(L,c)],
                [dot(r,[x*v for x,v in zip(c,d)])for r in L])
    E,F,G,H=[interp(c[1:1+k],[v[i]/d[i]for i in range(1,1+k)])for v,k in zip(actual(),(2,2,3,3))]
    assert (Q,E,F,G,H)==([j/2,-3*j/2-3*o/4,j+o],[o/2,-o/3],[-o/4,o/2],[o/4,z,-o/2],[-o/8,3*o/4,-o])
    p3=N([z,a,o])
    assert all(not at(p3,x)for x in c)
    def gate(x):return I(p3,x)+at(Q,x)*(p3[1]+p3[2]*at(E,x)+at(G,x))
    y=2*j/(2*j+o)
    Dy=at(Q,y)
    m1=y*y/2+Dy
    m2=y**3/3+at(E,y)*Dy
    wa=4*(m1-m2)
    t1=2*m2-m1
    t0=y-wa-t1
    w1=(at(H,y)*Dy-wa*a*d[1])/d[3]
    w0=(at(F,y)*Dy-wa*d[1]-w1*d[3])/d[2]
    L+=[[t0-w0,wa,w0,w1,t1-w1]]
    c+=[y]; d+=[Dy]
    dirty=[a,z,o,y]
    def clean(x,nodes,indices):
        m=[I([z]*k+Q,x)for k in range(len(nodes))]
        cw=[dot(p,m)/at(Q,u)for p,u in zip(cards(nodes),nodes)]
        req=[x**(k+1)/(k+1)-sum((w*(u**k if k else o)for w,u in zip(cw,nodes)),z)for k in range(4)]
        row=[z]*(len(nodes)+4)
        for i,p in zip((1,2,3,5),cards(dirty)):row[i]=dot(p,req)
        for i,w in zip(indices,cw):row[i]=w
        return row
    L+=[clean(y,[z,o],[0,4])]
    c+=[y]; d+=[z]
    if theta is not None:
        L+=[clean(theta,[z,o,y],[0,4,6])]
        c+=[theta]; d+=[z]
    assert [dot(r,[o]*len(c))for r in L]==c
    assert [dot(r,c)-x*x/2 for r,x in zip(L,c)]==d
    for p,v in zip((E,F,G,H),actual()):assert v==[at(p,x)*e for x,e in zip(c,d)]
    J=[dot(r,[x*x*v for x,v in zip(c,d)])for r in L]
    R=[dot(r,[x**4 for x in c])-x**5/5 for r,x in zip(L,c)]
    return L,c,d,y,Q,E,F,G,H,gate,dirty,J,R

K,j,x=field("j x",QQ)
o=K(1)
z,add,scale,mul,N,at,I,dot,cards,interp=make_arithmetic(o)
L,c,d,y,Q,E,F,G,H,gate,dirty,J,R=make(j,o)
assert gate(x)==-x*(x-1)*(2*x-1)*((2*j+1)*x-2*j)/8
assert I(N([z,o,o/2]),x)==x*x*(x-1)**2/4
assert at(Q,y)==-j/(2*j+1)**2
assert J[4]==o/48 and J[6]==J[4]*(2*y)**3*(3*(2*y)**2-15*(2*y)+20)/16
mu=R[4]/J[4]
M=N(dirty)
P4=add(add([z]*4+[o],[z,z]+scale(Q,-mu)),M,-(1-mu*Q[2]))
assert not P4[4]
P3=P4[:4]
u=-P3[0]/Q[0]
v=(o-at(P3,o))/at(Q,o)-u
assert all(h**4-mu*h*h*e==at(P3,h)+(u+v*h)*(at(Q,h)-e)for h,e in zip(c[:6],d[:6]))
Wc=I(add(add(P3,Q,u),[z]+Q,v),x)-x**5/5
assert Wc==-x*x*(x-1)**2*(x-y)/5
Wd=Wc+at(Q,x)*(P3[1]+P3[2]*at(E,x)+P3[3]*at(G,x)
      +u*(Q[1]+Q[2]*at(E,x)-at(F,x))
      +v*(Q[0]+Q[1]*at(E,x)+Q[2]*at(G,x)-at(H,x)))
fit=interp(dirty,[(R[i]-mu*J[i])/d[i]for i in (1,2,3,5)])
assert Wd-at(Q,x)*at(fit,x)==(2*j+1)*x*(x-o/2)*(x-o)*(x-y)**2/5
assert M==N([z,o,y,o/2])
print("Exact literal first six, both actual raw7 rank gates, terminal alias and contact ratio")

a,t=QQ(1),QQ(2)
L,c,d,y,*_=make(QQ(-13,11),a,t)
assert y==QQ(26,15)
literal=["","1/2","13/11 -13/11","-1/13 3/2 -11/26","37/156 2/3 -11/156 1/6",
    "76687/50625 18278/10125 -5291/1875 -212602/50625 275132/50625",
    "8021/16875 140608/374625 -12298/50625 -17576/16875 96668/50625 143/555",
    "113/507 64/111 -22/507 8/33 4/11 -16875/756613 13500/20449"]
assert L==[[QQ(h)for h in s.split()]for s in literal]
L=Matrix([r+[0]*(8-len(r))for r in L])
# Recover the clocks and low discrepancy from the literal L independently.
c=L*Matrix([1]*8)
d=L*c-c.applyfunc(lambda u:u*u/2)
F=Matrix([[u**k for k in range(5)]+[e*u**k for k in range(3)]for u,e in zip(c,d)])
D=F.inv()[:5,:]
assert Matrix([[QQ(1,k+1)*t**(k+1)for k in range(5)]])*D==L[-1,:]
@lru_cache(None)
def graft(t):
    return frozenset([tuple(sorted((*t,())))]+
       [tuple(sorted((*t[:i],v,*t[i+1:])))for i,u in enumerate(t)for v in graft(u)])
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(map(fac,t))
@lru_cache(None)
def phi(t):
    p=Matrix([1]*8)
    for u in t:p=p.multiply_elementwise(L*phi(u))
    return p
ts={()};n0=0; H=[];P=[]
for k in range(1,8):
    for tree in ts:
        h=D*phi(tree)
        if k<=5:
            assert h==Matrix([QQ(k,fac(tree))*(i==k-1)for i in range(5)])
            n0+=1
        elif k==6:
            H.append(h.col_join(Matrix([-QQ(6,fac(tree)),0])))
        elif max(map(size,tree))<=5:
            P.append(h.col_join(Matrix([0,-QQ(7,fac(tree))])))
    ts={v for tree in ts for v in graft(tree)}
assert (n0,len(H),len(P))==(17,20,28)
assert all(not h[0] and not sum(h[k]*t**k for k in range(7))for h in H+P)
assert Matrix.hstack(*H).rank()==3 and Matrix.hstack(*(H+P)).rank()==5
print("Literal j=-13/11, theta=2: all 17 low, rank 3 from 20 size-six, rank 5 including 28 actual prime-seven")
