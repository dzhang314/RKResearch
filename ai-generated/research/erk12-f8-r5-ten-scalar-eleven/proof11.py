"""Exact root definitions and outward rational-preconditioned fixed-point check."""
from pathlib import Path
from fractions import Fraction
import json
from flint import arb,ctx,fmpq
ctx.prec=576
Z,O=arb(0),arb(1)
P=O/2
N=3
def rat(x):
    if isinstance(x,list):return arb(fmpq(int(x[0]),int(x[1])))
    x=Fraction(x)
    return arb(fmpq(x.numerator,x.denominator))
def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
def mul(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):C[i+j]+=a*b
    return C
def pl(xs):
    f=[O]
    for t in xs:f=mul(f,[-t,1])
    return f
def at(f,y):
    z=0
    for c in f[::-1]:z=z*y+c
    return z
def prim(f):return [0]+[a/(j+1)for j,a in enumerate(f)]
def prod(xs):
    a=1
    for t in xs:a=a*t
    return a
class D:
    def __init__(self,v,d=None):
        self.v=v
        self.d=tuple(d)if d is not None else (Z,)*N
    def __add__(self,k):
        if not isinstance(k,D):return D(self.v+k,self.d)
        return D(self.v+k.v,(a+b for a,b in zip(self.d,k.d)))
    __radd__=__add__
    def __neg__(self):return D(-self.v,(-a for a in self.d))
    def __sub__(self,k):return self+-k
    def __rsub__(self,k):return k+-self
    def __mul__(self,k):
        if not isinstance(k,D):return D(self.v*k,(a*k for a in self.d))
        return D(self.v*k.v,(a*k.v+self.v*b for a,b in zip(self.d,k.d)))
    __rmul__=__mul__
    def __truediv__(self,k):
        if not isinstance(k,D):
            assert k!=0 and (not isinstance(k,arb)or not k.contains(0))
            return D(self.v/k,(a/k for a in self.d))
        assert not k.v.contains(0)
        m=self.v/k.v
        return D(m,((a-m*b)/k.v for a,b in zip(self.d,k.d)))
    def __rtruediv__(self,k):return D(k)/self
    def __pow__(self,i):
        assert isinstance(i,int)and i>=0
        if i==0:return D(O)
        return D(self.v**i,(i*self.v**(i-1)*a for a in self.d))
def val(z):return z.v if isinstance(z,D)else z
def nz(z):return not arb(val(z)).contains(0)
def ax(i,n):return [arb(j==i)for j in range(n)]
def solve(A,B):
    """Outward or exact Gaussian solve, choosing only interval nonzero pivots."""
    n=len(A)
    assert n and all(len(row)==n for row in A)and len(B)==n
    X=[list(a)+[b]for a,b in zip(A,B)]
    for j in range(n):
        k=max(range(j,n),key=lambda i:float(abs(arb(val(X[i][j])).mid())))
        X[j],X[k]=X[k],X[j]
        x=X[j][j]
        assert nz(x),(j,val(x))
        X[j]=[z/x if isinstance(z,(arb,D))else arb(z)/x for z in X[j]]
        for i in range(n):
            if i!=j:
                a=X[i][j]
                X[i]=[z-a*b for z,b in zip(X[i],X[j])]
    return [v[-1]for v in X]
def cardinal(xs):
    ws=[]
    for i,t in enumerate(xs):
        oth=xs[:i]+xs[i+1:]
        ds=prod(t-y for y in oth)
        assert nz(ds)
        ws.append(sum(a/(j+1) for j,a in enumerate(pl(oth)))/ds)
    return ws
r,m=O/3,O/2
OLD_ORDER=(5,2,1,4,3,0)
TAPS=[(i,j)for i in range(7)for j in range(i)]
PIV=(0,1,2,3,5,*range(7,23))
MISS=(4,6)
HZ=[Z,-O,3*O,-2*O]
F0=[Z,Z,O/2,-O,O/2]
FP=[]
for k in range(5):
    I=prim([Z]*k+HZ)
    FP.append([at(I,O)]+[-a for a in I[1:]])
D1=[f/(r*(r-m))for f in pl([Z,m])]
D2=[f/(m*(m-r))for f in pl([Z,r])]
D0=[f/(r*m)for f in pl([r,m])]
B=pl([Z,r,m])
BP=[[Z]*k+B for k in range(4)]
def ints(poly,x=O):return at(prim(poly),x)
def ell(a):return sum(x/(i+1)for i,x in enumerate(a)if i%2==0)
def sqrt(x):
    a=val(x)
    assert a>0
    q=a.sqrt()
    return D(q,(v/(2*q)for v in x.d))if isinstance(x,D)else q
def mesh(x,z):
    c=[rat('-.547'),rat('-.135'),x,z]
    H=mul([O,Z,-O],pl([Z,-r]+c))
    M=[ell([Z]*j+H)for j in range(4)]
    b0,b1=solve([[M[0],M[1]],[M[1],M[2]]],[-M[2],-M[3]])
    gap=sqrt(b1*b1-4*b0)
    nodes=[(-b1-gap)/2]+c+[(-b1+gap)/2]
    ys=[(O+nodes[i])/2 for i in OLD_ORDER]+[r,m,Z,O]
    w=cardinal(ys)
    return ys,w,(-b1-gap)/2,(-b1+gap)/2,(b0,b1)
def gate(X):
    s,t,u=X
    y,lam,z0,z1,qc=mesh(s,t)
    p=y[0]
    K=[a*(1-a)*(2*a-1)for a in y]
    WG=[[w*k*a**i for w,k,a in zip(lam,K,y)]for i in range(5)]
    H=BP+[D1]
    C=solve([[at(f,a)for a in y[:5]]for f in H],
            [ints(mul(F0,f))-u*at(f,y[5])for f in H])
    C=C+[u,Z,Z,Z,Z]
    A2=dot(C,[at(D2,a)for a in y])-ints(mul(F0,D2))
    U0=[1/(lam[i]*K[i]*prod(a-b for j,b in enumerate(y[:7])if i!=j))for i,a in enumerate(y[:7])]
    D10=[v*(a-p)for v,a in zip(U0,y[:7])]
    D00=[-ints(B,p)*v/U0[0]for v in U0]
    div=dot(C[:7],D10)
    assert nz(div)
    tt=(-A2*ints(B,m)-dot(C[:7],D00))/div
    dd=[a+b*tt for a,b in zip(D00,D10)]+[Z,Z,Z]
    E0=dot(C,[(a-m)*v for a,v in zip(y,dd)])
    def row(g,z):return [WG[g][i]*z[j]for i,j in TAPS]
    def rowh(z):return [C[i]*z[j]for i,j in TAPS]
    def pa(f):return [at(f,a)for a in y]
    def ia(f):return [ints(f,a)for a in y]
    IM=ints(B,m)
    A=[row(g,pa(f))for g,n in ((1,3),(2,3),(3,2),(4,1))for f in BP[:n]]
    b=[ints(mul(FP[g],f))for g,n in ((1,3),(2,3),(3,2),(4,1))for f in BP[:n]]
    for k in range(6):
        A.append([WG[0][i]*arb(j==k)for i,j in TAPS]);b.append(C[k])
    A.append([at(B,p)*arb(i==1 and j==0)for i,j in TAPS]);b.append(dd[1]+ints(B,y[1]))
    for g in (1,2):
        A.append(row(g,pa(D1)));b.append(ints(mul(FP[g],D1)))
        A.append(row(g,[v+IM*at(D2,z)for z,v in zip(y,dd)]));b.append(IM*ints(mul(FP[g],D2)))
    for f in (BP[1],D1):
        A.append(rowh(pa(f)));b.append(dot(C,ia(f))-A2*ints(f,m))
    A.append(rowh([v+IM*at(D2,z)for z,v in zip(y,dd)]))
    b.append(IM*(dot(C,ia(D2))-A2*ints(D2,m)))
    assert len(A)==23 and len(PIV)==21
    G=solve([A[i]for i in PIV],[b[i]for i in PIV])
    E=[E0]+[dot(A[i],G)-b[i]for i in MISS]
    return E,(y,lam,C,dd,A2,G,div,qc,z0,z1)
def jet(x):
    E,_=gate([D(t,ax(i,N))for i,t in enumerate(x)])
    return [z.v for z in E],[list(z.d)for z in E]
def inverse(A):
    return list(map(list,zip(*[solve(A,ax(i,len(A)))for i in range(len(A))])))
def wire(x):
    m,e=x.mid().man_exp();m,e=int(m),int(e)
    return [str(m<<e), '1']if e>=0 else [str(m),str(1<<(-e))]
def ticket():return Path(__file__).with_name('ticket11.json')
def make():
    xx=list(map(rat,['.36385062806823265','.6332747248730181','-.0022925585150400055']))
    for _ in range(6):
        a,M=jet(xx);u=solve(M,a)
        xx=[(x-d).mid()for x,d in zip(xx,u)]
    _,A=jet(xx);B=inverse(A)
    d={'center':list(map(wire,xx)),'preconditioner':[list(map(wire,row))for row in B],
       'radius':['1',str(10**56)]}
    ticket().write_text(json.dumps(d,indent=2)+'\n')
def check(verbose=True):
    d=json.loads(ticket().read_text())
    c=list(map(rat,d['center'])); P=[list(map(rat,v))for v in d['preconditioner']]
    r0=rat(d['radius']);assert r0>0
    X=[a+arb(0,r0)for a in c]
    f,_=gate(c)
    _,J=jet(X)
    e=max((abs(dot(p,f))/r0).upper()for p in P)
    con=max(sum(abs(arb(i==j)-dot(p,v))for j,v in enumerate(zip(*J))).upper()for i,p in enumerate(P))
    assert e<rat('1e-95')and con<rat('1e-31'),(e,con)
    _,A=gate(X)
    y,w,C,dd,aa,taps,div,qc,z0,z1=A
    assert all(v>rat('.019')for v in w)
    assert all(b-a>rat('.06')for a,b in zip(sorted(y),sorted(y)[1:]))
    assert rat('-.01982')<aa<rat('-.01981') and nz(div)
    assert all(abs(a)<rat('5/2')for a in taps)
    if verbose:
        print('Real common root in radius 1e-56: scaled displacement <1e-95, Jacobian contraction <1e-31.')
        print('All ten masses >.019, clock separation >.06, all 21 taps <2.5, h horizon read in (-.01982,-.01981).')
    return X,A
if __name__=='__main__':
    import sys
    if len(sys.argv)>1 and sys.argv[1]=='make':make()
    check()
