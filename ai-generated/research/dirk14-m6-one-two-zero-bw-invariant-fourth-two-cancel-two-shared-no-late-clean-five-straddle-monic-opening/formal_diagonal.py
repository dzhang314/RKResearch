from sympy import QQ
from sympy.polys.fields import field
from sys import argv
assert argv[1:] in ([], ['direct'])
direct=bool(argv[1:])
from math import prod
K,b,c,r=field("b,c,r",QQ)
a=K(1)
class E:
    def __init__(self,u):
        self.v=(*u,*[K(0)]*(3-len(u)))
        assert len(self.v)==3
    @classmethod
    def unit(cls,x):return E((K(x),))
    @staticmethod
    def conv(x):return x if isinstance(x,E) else E.unit(x)
    def __add__(self,q):
        q=E.conv(q)
        return E(tuple(a+b for a,b in zip(self.v,q.v)))
    __radd__=__add__
    def __neg__(self):return E(tuple(-a for a in self.v))
    def __sub__(self,q):return self+-E.conv(q)
    def __rsub__(self,q):return E.conv(q)+-self
    def __mul__(self,q):
        q=E.conv(q)
        return E(tuple(sum(self.v[i]*q.v[k-i] for i in range(k+1)) for k in range(3)))
    __rmul__=__mul__
    def __truediv__(self,q):
        q=K(q)
        return E(tuple(x/q for x in self.v))
def poly_roots(xs):
    v=[K(1)]
    for x in xs:v=[(-x*(v[i] if i<len(v) else 0)+(v[i-1] if i else 0)) for i in range(len(v)+1)]
    return v
def cards(xs):
    if direct:
        n=len(xs)
        a=[[x**k for x in xs]+[K(int(i==k-1)) for i in range(n)] for k in range(1,n+1)]
        for j in range(n):
            k=next(q for q in range(j,n) if a[q][j])
            a[k],a[j]=a[j],a[k]
            u=a[j][j]
            a[j]=[v/u for v in a[j]]
            for k in range(n):
                if k==j:continue
                q=a[k][j]
                a[k]=[v-q*w for v,w in zip(a[k],a[j])]
        assert all(a[j][k]==K(int(j==k)) for j in range(n) for k in range(n))
        return [r[n:] for r in a]
    return [[c/(t*prod(t-r for r in xs if r!=t)) for c in poly_roots([u for u in xs if u!=t])] for t in xs]
def row(M,b):
    return tuple(sum(x*k for x,k in zip(row,b)) for row in M)
def ip(xs,vs,r):
    return sum(v*prod((r-t)/(s-t) for t in xs if t!=s) for s,v in zip(xs,vs))
e=a**3/6
u0=b**3/6;v0=c**3/6;w0=r**3/6
M3=cards((a,b,c));M4=cards((a,b,c,r))
def init(X,Y):
    u=(u0-X)/(a*(b-a))
    d_b=b/2-u*(a/b)
    def l(t):return X*(3*a/2)+(X*(b-a/2)+b**3*(b-2*a)/12)*((t-a)/(b-a))
    def h(t):return X*(a/2)+(X*(d_b-a/2)+u*e)*((t-a)/(b-a))
    S=row(M3,(X*(c*c/2),X*(c**3/3+Y),X*(c**4/4)+Y*l(c)))
    P=S[0]*e+X*S[1]+Y*S[2]-Y*h(c)
    return u,d_b,l,h,S,P
X=E((u0,K(1)))
Y=E((v0,))
dummy=init(E.unit(u0),E((v0,K(1))))[-1]
der=dummy.v[1]
assert der
q=init(X,Y)[-1]
assert not q.v[0]
Y=E((v0,-q.v[1]/der))
q=init(X,Y)[-1]
assert not any(q.v[:2])
Y=E((v0,Y.v[1],-q.v[2]/der))
u,db,l,h,S,P=init(X,Y)
assert not any(P.v)
def first(t):
    return t**2*(t-1)/(b*b*(b-1))
def second(t):
    return 2*t*(t-b)*(t-1)/(b**5*(b-1)**2)
assert Y.v==(v0,first(c),second(c))
assert der==b**3*c/24
ts=(a,b,c)
LS=(X*Y*(9*a*a/5),Y*(u*a**4+db*b**4-b**5/5),
    sum(v*t**4 for v,t in zip(S,ts))-X*c**5/5)
KS=(X*Y*(a*a/2),Y*(u*e*a+X*db*b),sum(q*t*d for q,t,d in zip(S,ts,(E.unit(e),X,Y))))
lr=ip(ts,LS,r);kr=ip(ts,KS,r)

def qr(Z):
    B=row(M4,(X*Y*r*r/2,X*Y*(r**3/3+Z),X*Y*r**4/4+Z*Y*l(r),X*Y*r**5/5+Z*lr))
    np=B[0]*e+B[1]*X+B[2]*Y+B[3]*Z-Y*h(r)*Z
    ny=B[0]*e*a+B[1]*X*b+B[2]*Y*c+B[3]*Z*r-kr*Z
    return np,ny-np*r
Z=E((w0,))
p,l0=qr(Z)
p_,l_ = qr(E((w0,K(1))))
assert not l0.v[0]
dz=l_.v[1]-l0.v[1]
assert dz
Z=E((w0,-l0.v[1]/dz))
q,l0=qr(Z)
assert not any(q.v[:2])
Z=E((w0,Z.v[1],-l0.v[2]/dz))
q,l0=qr(Z)
assert Z.v==(w0,first(r),second(r))
assert dz==b**3*c**3*r*r/720
assert not any(q.v) and not any(l0.v)

print('formal rational-function diagonal contacts vanish modulo (X-b^3/6)^3')
