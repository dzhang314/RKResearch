"""Exact algebraic Beta inlet on a physically active old-double clock."""
from math import factorial, prod
from functools import cache
from flint import fmpq as Q, fmpq_poly as P, arb, ctx
ctx.prec=220
gate=P([9216,-420480,8917080,-115658520,1010932765,-6180356100,
        26572042200,-78936204600,154745761500,-180652032000,95265720000])
lower,upper=Q(11067258225358803336365514666802,10**32),Q(11067258225358803336365514666803,10**32)
assert gate(lower)*gate(upper)<0
# Every computed denominator is a unit in this rational quotient; it
# consequently specializes at every root of the specified sign-change box.
class A:
    __slots__=('p',)
    def __init__(self,x=0):
        self.p=x.p if isinstance(x,A) else x%gate if isinstance(x,P) else P([x])
    def __add__(self,y):return A(self.p+A(y).p)
    __radd__=__add__
    def __neg__(self):return A(-self.p)
    def __sub__(self,y):return self+-A(y)
    def __rsub__(self,y):return A(y)+-self
    def __mul__(self,y):return A(self.p*A(y).p)
    __rmul__=__mul__
    def __truediv__(self,y):
        d,s,_=A(y).p.xgcd(gate)
        assert d.degree()==0 and d[0]!=0
        return A(self.p*s/d[0])
    def __rtruediv__(self,y):return A(y)/self
    def __pow__(self,n):
        assert n>=0
        out=A(1);z=self
        while n:
            if n%2:out=out*z
            z=z*z;n//=2
        return out
    def __eq__(self,y):return self.p==A(y).p
    def encl(self):
        c=arb((lower+upper)/2,(upper-lower)/2)
        v=arb(0)
        for d in reversed(self.p.coeffs()):v=v*c+arb(d)
        return v

def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),A())
def zpoly(x):return [A(x)]
def mul(a,b):
    w=[A()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):w[i+j]=w[i+j]+x*y
    return w
def val(a,x):
    out=A()
    for q in reversed(a):out=out*x+q
    return out
def nodes(xs):
    p=zpoly(1)
    for x in xs:p=mul(p,[-x,A(1)])
    return p
def beta(k,m):return A(Q(factorial(k),factorial(k+m+1)))
def fun(p,m):return sum((x*beta(k,m)for k,x in enumerate(p)),A())
def rule(xs,m):
    out=[]
    for i,x in enumerate(xs):
        p=nodes(xs[:i]+xs[i+1:])
        out.append(fun(p,m)/val(p,x))
    return out
def clocks(A0):return [sum(r,A())for r in A0]
def pad(p,n):return p+[A()]*(n-len(p))
def tape(w):
    return [[A(),A(1),(18*w+12)/(-24*w),(4*w+12)/(24*w),-3/(24*w)],
            zpoly(0),[A(),A(),12*w/(12*(w-1)),(-4*w-8)/(12*(w-1)),3/(12*(w-1))],
            [A(),A(),-8*w/(48*(w-2)),8*w/(48*(w-2)),-(w+2)/(48*(w-2))],
            [A(),A(),-4*w/(48*(w-2)),8/(48*(w-2)),(w-4)/(48*(w-2))],
            [A(),A(),4/(4*w*(w-2)*(w-1)),-4/(4*w*(w-2)*(w-1)),1/(4*w*(w-2)*(w-1))]]
def L(x):return x**3*(3*x*x-15*x+20)/48
def K(x,w):return x*x*(x-2)**2*(x-w)
def LL(x):return 5*x*x*(x-2)**2/16
def KK(x,w):return x*(x-2)*(-4*w*x+4*w+5*x*x-6*x)
def grow(M,x,w,taps):
    p=tape(w)
    rr=pad([val(a,x)for a in p],len(M))
    for i,at,j in taps:
        pp=pad([val([k*a1 for k,a1 in enumerate(a) if k],at)for a in p],len(M))
        pp[i]=pp[i]-1
        rr=[u-j*v for u,v in zip(rr,pp,strict=True)]
    assert sum(rr,A())==x
    return M+[rr]
def old6(w):
    cast=lambda ss:list(map(A,ss))
    return [[],cast([Q(2,3)]),cast([Q(1,4),Q(3,4)]),cast([1,-3,4]),cast([-1,6,-4,1]),
            [w*(4*w*w-13*w+12)/12,-3*w*w*(w-2)/4,w*w*(w-1)/3,
             -w*w*(w-3)*(w-1)/12,w*w*(w-2)*(w-1)/12]]

@cache
def size(t):return 1+sum(size(ch)for ch in t)
@cache
def density(t):return size(t)*prod(density(ch)for ch in t)
def graft(t):
    yield tuple(sorted(t+((),)))
    for j,u in enumerate(t):
        for v in graft(u):yield tuple(sorted(t[:j]+(v,)+t[j+1:]))
layers=[{()}]
for _ in range(6):layers.append({v for s in layers[-1]for v in graft(s)})
assert list(map(len,layers))==[1,1,2,4,9,20,48]
def engine(A0):
    @cache
    def F(t):
        sons=[U(s)for s in t]
        return [prod((p[i]for p in sons),start=A(1))for i in range(len(A0))]
    @cache
    def U(t):
        return [size(t)*dot(r,F(t)[:j])for j,r in enumerate(A0)]
    return F,U
def check(A0,q,m,k):
    f,_=engine(A0)
    total=0
    for n,S in enumerate(layers[:k],1):
        assert all(dot(q,f(t))==beta(n-1,m)for t in S)
        total+=len(S)
    return total
def unscaled(A0,q,m,k):
    @cache
    def phi(t):
        sons=[phi(s)for s in t]
        return [prod((dot(r,p[:i])for p in sons),start=A(1))for i,r in enumerate(A0)]
    count=0
    for n,S in enumerate(layers[:k],1):
        assert all(dot(q,phi(t))==beta(n-1,m)*n/density(t)for t in S)
        count+=len(S)
    return count
def lift(n,I,a):
    q=[A()]*n
    for i,x in zip(I,a,strict=True):q[i]=x
    return q
def adj(A0,q):
    return [sum((q[i]*A0[i][j]for i in range(j+1,len(A0))),A())for j in range(len(A0))]

def solve():
    h=A(P([0,1])); w=A(Q(3,2))
    m=4
    # Polynomial J(X)=h^5 (L(X/h)-5 K(X/h,w)/16) for w=3/2.
    p=[A(),A(),180*h**3/96,-260*h**2/96,135*h/96,A(Q(-24,96))]
    aa=fun([A()]+p,m)/fun(p,m)
    p3=nodes([A(),2*h,w*h])
    p4=mul(p3,[-aa,A(1)])
    rr=fun([A()]+p4,m)/fun(p4,m)
    c=[A(),2*h,w*h,rr,aa]
    for j,x in enumerate(c):
        for y in c[:j]:
            _=1/(x-y)
    assert fun(nodes(c),4)==fun(nodes(c),5)==0
    R4,R5=rule(c,4),rule(c,5)
    r,a=rr/h,aa/h
    A7=grow(old6(w),A(2),w,[])
    assert A7[-1]==[(2*x+y)/3 for x,y in zip(pad(A7[3],6),pad(A7[4],6),strict=True)]
    A8=grow(A7,w,w,[])
    A9=grow(A8,r,w,[(7,w,K(r,w)/KK(w,w))])
    H0=[A(),L(A(2)),L(w),L(r)-A(Q(5,16))*K(r,w)]
    Ha=-dot(R4[:-1],H0)/R4[-1]
    H=H0+[Ha]
    assert KK(w,w)!=0 and LL(w)/KK(w,w)==Q(5,16)
    assert dot(R4,H)==dot(R5,H)==0
    b0,b1=L(a)-Ha,K(a,w)
    det=LL(w)*KK(r,w)-LL(r)*KK(w,w)
    T0=(KK(r,w)*b0-LL(r)*b1)/det
    T1=(LL(w)*b1-KK(w,w)*b0)/det
    A10raw=grow(A9,a,w,[(7,w,T0),(8,r,T1)])
    A10=[[h*x for x in row]for row in A10raw]
    II=[0,6,7,8,9]
    R4,R5=lift(10,II,R4),lift(10,II,R5)
    assert clocks(A10)==[A(),2*h/3,h,2*h,2*h,w*h,2*h,w*h,rr,aa]
    for q,k in ((R4,4),(R5,5)):
        assert check(A10,q,k,6)==unscaled(A10,q,k,6)==37
    F,U=engine(A10)
    for n in range(1,6):
        for t in layers[n-1]:
            z=U(t); eps=2*z[3]+z[4]-3*(2*h)**n
            assert all(z[i]==c0**n+(eps*e if n==5 else 0)
                       for i,c0,e in zip(II,c,H,strict=True))
    sigma=lambda t:F(t)[6]-(2*F(t)[3]+F(t)[4])/3
    special=tuple(((((),),),)*2)
    assert size(special)==7
    assert all(sigma(t)==(-32*h**6 if t==special else 0)for S in layers for t in S)
    y=2*h
    q=R4+[A()]
    q[6]=R4[6]/2
    q[-1]=q[6]
    assert q[-1]!=0
    A11=A10+[[(a5-a4)/q[-1]for a5,a4 in zip(R5,adj(A10,q[:-1]),strict=True)]]
    assert sum(A11[-1],A())==y and adj(A11,q)==R5+[A()]
    assert q[6]!=0 and R4[6]!=0 and R5[6]!=0
    assert check(A11,q,4,7)==unscaled(A11,q,4,7)==85
    assert all(0 not in x.encl()for x in (q[6],q[-1],det))
    print('rational sign-change certificate for a real degree-ten root')
    print('old physical active clocks (e,z,r,a):',*[s.encl().str(7)for s in c[1:]])
    print('both Beta four and five on ten strict rows: 37 each, two original rooted recursions')
    print('physical 7 is active; its raw pair difference is exactly one original size-seven square shape')
    F11,_=engine(A11)
    assert all(F11(t)[10]==F11(t)[6] for S in layers[:6] for t in S)
    assert all(F11(t)[10]==F11(t)[6] for t in layers[6] if len(t)>1)
    t=(tuple([()]*5),)
    a=F11(t)[10]-F11(t)[6]
    assert 0 not in a.encl()
    print('nonunit e repeat; paid split and literal size-seven unary difference:',
          q[-1].encl().str(7),a.encl().str(7))
    print('true fourth Beta on eleven strict rows: 85 in each rooted recursion')
    return A10,R4,R5,A11,q

if __name__=='__main__':
    solve()
