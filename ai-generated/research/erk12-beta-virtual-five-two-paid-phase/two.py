"""Exact shared-pole paid size-six pencil with a coupled actual family slope."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk12-beta-virtual-five-paid-mode'))
from mode import Q,qt,H,TT,size,qqtree,solve,rect,pad,HP,E,X0,QE,F,FP,FQ,alg,shape,fe,fe4,fe5,I,sign
from gate import ev,nod,l1,pw,dot,sol
from pole import bracket,ibro,derivative,rem
from math import prod
import sympy as s

POLE=Q(51,100);P0=Q(1,84);Q0=Q(1,42)
CP=[423360,-2079729,1265330,1494176]
FIX=list(map(Q,['6/25','49/50','-3','19/20']))
# FIX are z1,z2,z3,final; the other four receiver sites are roots of V4.
def pol(a,z):
    r=z*0
    for v in reversed(a):r=z*r+v
    return r
def mul(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):z[i+j]+=u*v
    return z
def makef():
    x=s.Symbol('X');c=lambda T:sum(s.Rational(v)*x**j for j,v in enumerate(T))
    H0=c(HP);r=x-s.Rational(POLE)
    inv=s.invert(r*r,H0,x)
    f=s.Poly(inv,x)
    return [Q(str(v))for v in f.all_coeffs()[::-1]]
INV=makef()
def psi(A):
    q=l1(A)-P0*A[0]-QE*pol(A,E)
    return q
def lam(A):return psi(rem(mul(A,INV),HP))
MOM=[lam([0]*j+[1])for j in range(13)]
def func(a):
    assert len(a)<=len(MOM)
    return sum(v*w for v,w in zip(a,MOM))
def cubic_check():
    X=s.Symbol('X')
    q=X*(X-s.Rational(E));x,e,po=map(s.Rational,(X0,E,POLE))
    d=x+x*(x-e)/(2*(2*x-e))
    IF=q*q*(X-d)
    H0=sum(s.Rational(a)*X**i for i,a in enumerate(HP));L=(X-e)*H0
    B=IF*(X-po)*L.subs(X,x)-IF.subs(X,x)*(x-po)*L
    D,R=s.div(B,X*(X-e)*(X-x),X)
    assert R==0
    c=s.Poly(sum(v*X**i for i,v in enumerate(CP)),X)
    assert s.Poly(D,X).monic()==c.monic() and c.is_irreducible
    J=s.Poly(s.div(H0,X,X)[0]*(X-e),X)
    assert s.integrate((1-X)*J.as_expr(),(X,0,1))/J.eval(0)==s.Rational(Q0)
    assert all(l1(mul(HP,[0]*i+[1]))==QE*pol(HP,E)*E**i for i in range(6))
    assert l1(mul(HP,HP))==QE*pol(HP,E)**2

def field():
    cubic_check();alg.MOD=FP([FQ(v,CP[-1])for v in CP])
    y=F(FP([0,1]));assert not pol(CP,y)
    return y
def yr():
    l,r=Q(254,1000),Q(256,1000)
    assert pol(derivative(CP),I(l,r)).sign()
    return bracket(CP,l,r,185)
def clocks(y):
    fixed=[y]+[y*0+q for q in FIX]
    B=nod(fixed)
    U=[func([0]*j+B)for j in range(8)]
    V=sol([[U[i+j]for j in range(4)]for i in range(4)],[-a for a in U[4:]])+[y*0+1]
    N=mul(B,V);Nj=derivative(N)
    # W(c) = Λ_X[(N(X)-N(c))/(X-c)]
    W=[sum(N[i+j+1]*MOM[j]for j in range(len(N)-1-i))for i in range(9)]
    return fixed,B,V,N,Nj,W
def p_at(y,Nj,W):
    return (y-POLE)*(y-POLE)*pol(W,y)/pol(Nj,y)
def Hk(y):return pol(HP,y)/(y-POLE)
def raw_base(y,C,exact=True):
    e,x=C(E),C(X0)
    A=[[]]+[[qt(E)*qt(v)for v in row]for row in fe]
    L=[qt(E)*qt(v)for v in fe4];B=[qt(E)*qt(v)for v in fe5]
    for i,t in enumerate((0,-1,2)):
        A.append([a+t*(b-a)for a,b in zip(L,B,strict=True)]+[H.zero]*i)
    T4=[t for t in TT if size(t)<=4]
    FF=qqtree(A,TT,H)
    A.append(solve([FF[t]for t in T4],[qt(X0)**size(t)/size(t)for t in T4],H))
    FF=qqtree(A,TT,H)
    A=[[C(str(v))for v in row]for row in A]
    L,B=[C(str(v))for v in L],[C(str(v))for v in B]
    FF={t:[C(str(v))for v in a]for t,a in FF.items()}
    def tap(a,t):return sum(b*f for b,f in zip(a,FF[t]))
    S={t:2*(tap(B,t)-tap(L,t))for t in TT}
    ee={t:(tap(A[-1],t)-pw(x,size(t))/size(t))/Hk(x)for t in TT}
    a={t:(ee[t]-S[t])/(x-e)for t in TT}
    b={t:S[t]-(e-POLE)*a[t]for t in TT}
    if exact:
        assert all(not a[t] and not b[t]for t in T4)
        assert any(a[t]*b[u]!=a[u]*b[t]for t in TT for u in TT)
        assert all(tap(B,t)==pw(e,size(t))/size(t)for t in TT)
    def primitive(t,v):return pw(v,size(t))/size(t)+a[t]*pol(HP,v)+b[t]*Hk(v)
    A.append(rect(list(FF.values()),[primitive(t,y)for t in TT],8,C,exact))
    G=shape(A,TT)
    cols=[rect([G[t]for t in TT],[C(int(size(t)==j))/j+HP[j]*a[t]for t in TT],9,C,exact)
          for j in range(1,6)]
    kk=rect([G[t]for t in TT],[b[t]for t in TT],9,C,exact)
    return A,cols,kk,a,b
def row(c,cols,kk):
    return [sum(pw(c,j)*w for j,w in enumerate(col,1))+Hk(c)*h
             for col,h in zip(zip(*cols,strict=True),kk,strict=True)]

class Z:
    """Separable quartic evaluation algebra over the oriented cubic field."""
    V=None
    __slots__=('a',)
    def __init__(self,k=0):
        if isinstance(k,Z):self.a=k.a
        elif isinstance(k,list):self.a=rem([F(v)for v in k],Z.V)
        else:self.a=[F(k)]+[F(0)]*3
    def __bool__(u):return any(u.a)
    def __eq__(u,v):return u.a==Z(v).a
    def __add__(u,v):return Z([a+b for a,b in zip(u.a,Z(v).a,strict=True)])
    __radd__=__add__
    def __neg__(u):return Z([-a for a in u.a])
    def __sub__(u,v):return u+-Z(v)
    def __rsub__(u,v):return Z(v)+-u
    def __mul__(u,v):return Z(mul(u.a,Z(v).a))
    __rmul__=__mul__
    def __truediv__(u,v):
        v=Z(v)
        if not any(v.a[1:]):return Z([a/v.a[0]for a in u.a])
        L=[(v*Z([0]*j+[1])).a for j in range(4)]
        inv=sol(list(map(list,zip(*L,strict=True))),[F(1)]+[F(0)]*3)
        return u*Z(inv)
    def __rtruediv__(u,v):return Z(v)/u
def trc(k):
    V=Z.V[::-1];S=[F(4)]
    for j in range(1,4):S.append(-sum(V[i]*S[j-i]for i in range(1,j))-j*V[j])
    return dot(S,Z(k).a)

def coeff_pack():
    y=field()
    A,cols,k,a,b=raw_base(y,F)
    fixed,B,V,N,Nj,W=clocks(y)
    assert all(not func([0]*j+N)for j in range(4))
    # Raw fixed-stage arrays are the first 11, three fixed ordin, and
    # terminal. They do not read the four omitted tail-root rows.
    for z in fixed[1:]:
        A.append(pad(row(z,cols,k),len(A)))
    p=[F(P0)]+[F(0)]*5+[F(QE),F(-QE/3),F(QE/3),F(0)]+[p_at(c,Nj,W)for c in fixed]
    assert all(p[i]for i in [0,6,7,8]+list(range(10,15)))
    Z.V=V
    t=Z([0,1]);w=p_at(t,Nj,W)
    assert w and w*(1/w)==1
    r=row(t,cols,k)
    c=[sum(t0,F(0))for t0 in A]
    assert [sum(r,Z(0))]==[t]
    assert len(A)==len(p)==15
    for j in range(11):
        assert dot(p,[pw(u,j)for u in c])+trc(w*pw(t,j))==Q(1,(j+1)*(j+2))
    def pay(f):
        return sum(p[i]*pol(f,c[i])for i in range(10,len(A)))+trc(w*pol(f,t))
    for j in range(6):
        assert not pay([0]*j+HP)
        assert not (sum(p[i]*pw(c[i],j)*Hk(c[i])for i in range(10,len(A)))+trc(w*pw(t,j)*Hk(t)))
    for j in (0,1):
        assert not pay(HP)  # raw mode remains actual below
    hh=[(pol(HP,u),Hk(u))for u in c[10:]]
    hht=(pol(HP,t),Hk(t))
    for i,j in ((0,0),(0,1),(1,1)):
        assert not (sum(q*g[i]*g[j]for q,g in zip(p[10:],hh,strict=True))+trc(w*hht[i]*hht[j]))
    print('Exact ordinary paid H,K linear moments and all three paired square/mixed moments.')
    return A,p,c,r,w,t,a,b

def audit_real():
    y=yr()
    A,cols,k,_,_=raw_base(y,I,False)
    fixed,B,V,N,Nj,W=clocks(y)
    ref=[I(0)]+[bracket(HP,Q(i,1000),Q(j,1000))for i,j in [(84,86),(265,267),(734,735),(915,916)]]
    assert all(pol(B,r).sign()==1 for r in ref)
    roots=[ibro(V,a.hi,b.lo,150)for a,b in zip(ref,ref[1:])]
    ordc=fixed[:-1]+roots+[fixed[-1]]
    pts=[I(0),I(E),I(X0),I(POLE)]+ordc+ref[1:]
    assert all((a-b).sign()for i,a in enumerate(pts)for b in pts[i+1:])
    assert all(p_at(a,Nj,W).sign()for a in ordc)
    assert A[10][9].sign()
    for x in ordc[1:]:
        A.append(pad(row(x,cols,k),len(A)))
    c=[sum(a,I(0))for a in A[:9]]+[I(X0)]+ordc
    p=[I(P0)]+[I(0)]*5+[I(QE),I(-QE/3),I(QE/3),I(0)]+[p_at(x,Nj,W)for x in ordc]
    defect=6*sum(q*sum(v*pw(c[j],5)for j,v in enumerate(r))for q,r in zip(p,A,strict=True))-Q(1,56)
    assert defect.sign()
    print('Outward y and actual A[y,x]:',y.show(),A[10][9].show())
    print('Four separated real ordinary roots:',*[t.show()for t in roots])
    print('Nonflat size-seven true real defect:',defect.show())

if __name__=='__main__':
    coeff_pack();audit_real()
