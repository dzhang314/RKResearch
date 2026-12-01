"""Exact rational brackets for the moving one-endpoint Jacobi first-two gate."""
from fractions import Fraction as F

class I:
    __slots__=('l','u')
    def __init__(self,l=0,u=None):
        self.l,self.u=F(l),F(l if u is None else u)
        assert self.l<=self.u
    @staticmethod
    def co(v):return v if isinstance(v,I) else I(v)
    def __add__(a,b):
        b=I.co(b);return I(a.l+b.l,a.u+b.u)
    __radd__=__add__
    def __neg__(a):return I(-a.u,-a.l)
    def __sub__(a,b):return a+-I.co(b)
    def __rsub__(a,b):return I.co(b)+-a
    def __mul__(a,b):
        b=I.co(b);v=[x*y for x in (a.l,a.u)for y in (b.l,b.u)];return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=I.co(b);assert b.sign()
        return a*I(1/b.u,1/b.l)
    def __rtruediv__(a,b):return I.co(b)/a
    def __pow__(a,n):
        assert n>=0
        u=I(1)
        for _ in range(n):u=u*a
        return u
    def sign(a):return int(a.l>0)-int(a.u<0)
    def __repr__(a):return f'[{float(a.l):.15g},{float(a.u):.15g}]'

class AD:
    __slots__=('x','d')
    def __init__(self,x,d=0):self.x,self.d=I.co(x),I.co(d)
    @staticmethod
    def co(v):return v if isinstance(v,AD) else AD(v)
    def __add__(a,b):
        b=AD.co(b);return AD(a.x+b.x,a.d+b.d)
    __radd__=__add__
    def __neg__(a):return AD(-a.x,-a.d)
    def __sub__(a,b):return a+-AD.co(b)
    def __rsub__(a,b):return AD.co(b)+-a
    def __mul__(a,b):
        b=AD.co(b);return AD(a.x*b.x,a.d*b.x+a.x*b.d)
    __rmul__=__mul__
    def __truediv__(a,b):
        b=AD.co(b)
        return AD(a.x/b.x,(a.d*b.x-a.x*b.d)/(b.x*b.x))
    def __rtruediv__(a,b):return AD.co(b)/a
    def __pow__(a,n):
        assert n>=0
        u=AD(1)
        for _ in range(n):u=u*a
        return u

J5=[F(x,462)for x in (-6,105,-560,1260,-1260,462)]
J6=[F(x,1716)for x in (7,-168,1260,-4200,6930,-5544,1716)]
A=F(1163827583,10**10)
B=F(1163827584,10**10)
COARSE=[(F(a,10000),F(b,10000))for a,b in ((600,602),(2023,2025),(4082,4084),(6370,6372),(8386,8388),(9678,9680))]
def ev(p,x):
    u=0
    for b in reversed(p):u=u*x+b
    return u
def deriv(p):return [i*b for i,b in enumerate(p)if i]
def ip(p):return [F(0)]+[b/(i+1)for i,b in enumerate(p)]
def mul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,u in enumerate(p):
        for j,v in enumerate(q):r[i+j]+=u*v
    return r
def Q(x,a):return ev(J6,x)+a*ev(J5,x)
def bis(alpha,abits):
    s,t=abits
    v=Q(s,alpha)
    assert v*Q(t,alpha)<0
    for _ in range(110):
        x=(s+t)/2
        w=Q(x,alpha)
        if not w:return I(x)
        if v*w>0:s,v=x,w
        else:t=x
    return I(s,t)
def h2(y,r,l):
    return y*(y-r)*(y-r/2)*(y-l)
def int2(y,r,l):
    return y**5/5-(3*r/2+l)*y**4/4+(r*r/2+3*r*l/2)*y**3/3-r*r*l*y*y/4
def int1(y,r):
    return y**5/5-r*y**4/2+r*r*y**3/3
def R(y):return ev(J5,y)/(1-y)
def scalar(rs):
    q,v,l=rs[2],rs[3],rs[5]
    return R(l)*int2(v,q,l)-R(v)*int2(l,q,l)

def verify():
    for J in (J5,J6):
        assert J[-1]==1
        assert all(sum(b/(i+j+2)for i,b in enumerate(J))==0 for j in range(len(J)-1))
    assert [J5[0],sum(J5),sum(ip(J5))]==[F(-1,77),F(1,462),F(-1,2772)]
    assert [J6[0],sum(J6),sum(ip(J6))]==[F(7,1716),F(1,1716),F(1,12012)]
    mu=sum(b/(i+2)for i,b in enumerate(mul(J5,J5)))
    assert mu>0
    assert (-sum(J6)/sum(J5),-J6[0]/J5[0],-sum(ip(J6))/sum(ip(J5)))==(F(-7,26),F(49,156),F(3,13))
    assert F(-7,26)<A<B<F(3,13)
    xs=[bis(A,t)for t in COARSE];ys=[bis(B,t)for t in COARSE]
    for x,y in zip(xs,ys,strict=True):assert x.l>y.u
    V=[I(y.l,x.u)for x,y in zip(xs,ys,strict=True)]
    for v in V:
        assert Q(v.l,A)*Q(v.l,B)>0 and Q(v.u,A)*Q(v.u,B)>0
        assert Q(v.l,A)*Q(v.u,A)<0
    assert 0<V[0].l and V[-1].u<1 and all(U.u<W.l for U,W in zip(V,V[1:]))
    sl,sr=scalar(xs),scalar(ys)
    assert sl.u<-F(9,10**16) and sr.l>F(22,10**16)
    al=I(A,B)
    dp=[ev(deriv(J6),x)+al*ev(deriv(J5),x)for x in V]
    ms=[ev(J5,x)for x in V]
    assert all(t.sign() for t in dp+ms)
    ds=[-m/d for m,d in zip(ms,dp,strict=True)]
    der=scalar([AD(x,d)for x,d in zip(V,ds,strict=True)]).d
    assert F(32,10**6)<der.l and der.u<F(33,10**6)
    r,v,l=V[2],V[3],V[5]
    a,b,m=V[4]/r,v/r,l/r
    delta4=6*a*b-4*a-4*b+3
    deltam=2*a*b*m-a*b-a*m-b*m+m
    assert all(u.sign() for u in (2*a-1,2*b-1,delta4,deltam))
    det=h2(v,r,l)*l*l*(l-r)**2
    assert det.u<-F(6,1000)
    lam=[mu/(x*p*q)for x,p,q in zip(V,ms,dp,strict=True)]
    assert all(z.l>F(1,100) for z in lam)
    lzero=(F(1,12012)-al/2772)/Q(I(0),al)
    assert lzero.l>F(1,100)
    m0=-mu/Q(I(0),al)
    T=mu*(-J5[0]/Q(I(0),al)+sum(J5)/Q(I(1),al))
    k=lam[2]*(R(r)-R(l)*int1(r,r)/int1(l,r))
    assert k.sign() and (T-k*ev(J5,r)).sign()
    print('exact root-window and positive-mass bounds paid; mu:',mu)
    print('signs on rational bracket ends:',sl,sr)
    print('uniform implicit derivative enclosure:',der)
    print('physical first-two determinant and old pivots:',det,delta4,deltam)
    print('live paired k and final-r denominator:',k,T-k*ev(J5,r))
    print('PASS: unique real first-two anchor, all actual quartic scalar rows attach')
    return V
if __name__=='__main__':verify()
