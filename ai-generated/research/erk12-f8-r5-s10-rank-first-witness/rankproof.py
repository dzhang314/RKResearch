"""Exact root definitions and outward rational-preconditioned fixed-point check."""
from pathlib import Path
from fractions import Fraction
import json
from flint import arb,ctx,fmpq
ctx.prec=576
Z,O=arb(0),arb(1)
P=O/2
N=5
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
def I(y,r,k):return y**(k+3)/(k+3)-r*y**(k+2)/(k+2)
def q(y,p,r):return y*(y-r)*(y*y-(4*p+3*r)*y/5+2*p*r/5)
def IQ(y,p,r):return y*y*(y-p)*(y-r)*(y-r)/5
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
J=[Z,O,-O]
K=[Z,-O,3*O,-2*O]
F0=[Z,Z,O/2,-O,O/2]
FP=[]
for k in range(3):
    I=prim([Z]*k+K)
    FP.append([at(I,O)]+[-a for a in I[1:]])
D0=[a/(r*m)for a in pl([r,m])]
D1=[a/(r*(r-m))for a in pl([Z,m])]
D2=[a/(m*(m-r))for a in pl([Z,r])]
B=pl([Z,r,m])
F=pl([Z,m,m/2])
B2=[Z,Z]+B;B3=[Z,Z,Z]+B
TAPS=[(i,j)for i in range(7)for j in range(i)]
LATE=[(i,j)for i in range(3,7)for j in range(3,i)]
SUBROW=(1,2,3,4,5)
SUBCOL=(0,1,2,3,5)
FR=4
def ints(f,x=O):return at(prim(f),x)
def lists(*fs):return list(zip(*fs))
def dotm(w,M):
    return [dot(w,c)for c in zip(*M)]
def mv(M,V):
    return [dot(x,V)for x in M]
def zero():
    return [[Z]*7 for _ in range(7)]
def sqrt(x):
    v=val(x);assert v>0
    q=v.sqrt()
    return D(q,(a/(2*q)for a in x.d))if isinstance(x,D)else q
def second(p):
    u=p/m
    a=-24+60*u-36*u*u
    b=24-23*u-44*u*u+45*u**3
    c=-36*u+79*u*u-45*u**3
    assert nz(a)
    return m*(-b+sqrt(b*b-4*a*c))/(2*a)
def before(p,t):
    s=second(p)
    Q=pl([Z,Z,p,m,m]);IQ=[v/5 for v in Q]
    q=[i*v for i,v in enumerate(IQ)if i]
    a=-ints(B,p)
    gp=at(IQ,s)/at(q,p)
    b=gp*at(B,p)-ints(B,s)
    kap=-ints(F,p)/((p-m)*a)
    GP,GS,d=solve([[at(B,p),at(B,s),-O],[at(F,p),at(F,s),-kap*(t-m)],
        [at(q,p),at(q,s),Z]],[ints(B,t),ints(F,t),ints(q,t)])
    roots=[p,s,t,r,m]
    N=mul(J,pl(roots))
    hh=[mul(J,pl(roots[:j]+roots[j+1:]))for j in range(3)]
    E=[[ints([Z]*j+N)for j in range(4)],[ints([Z]*(j+1)+N)for j in range(4)]]
    E.append([d*ints([Z]*j+hh[2])-(s-t)/(s-p)*a*ints([Z]*j+hh[0])
        -(t-p)/(s-p)*b*ints([Z]*j+hh[1])for j in range(4)])
    cf=solve([e[:3]for e in E],[-e[-1]for e in E])+[O]
    return s,q,a,b,d,kap,gp,GP,GS,cf
def gate(G):
    p,t,z0,z1,z2=G
    s,q,ap,bs,dt,kap,gp,GP,GS,cf=before(p,t)
    y=[p,s,t,z1,r,z2,z0,m,Z,O];lam=cardinal(y)
    K0=[a*(1-a)*(2*a-1)for a in y[:7]]
    W=[[v*k*a**j for v,k,a in zip(lam[:7],K0,y[:7])]for j in range(3)]
    R=[1/(w*k*prod(a-v for j,v in enumerate(y[:7])if i!=j))
                                for i,(a,w,k) in enumerate(zip(y[:7],lam[:7],K0))]
    db=[v*((s-a)/(s-p)*ap/R[0]+(a-p)/(s-p)*bs/R[1])for a,v in zip(y[:7],R)]
    V=[B,F,q]
    A=[[at(f,u)for u in y[:3]]for f in V]
    DD=zero(); DD[1][0]=gp;DD[2][:2]=[GP,GS]
    U=[]
    for i in range(3,7):
        z=y[i]
        DD[i][:3]=solve(A,[ints(B,z)+db[i],ints(F,z)+kap*(z-m)*db[i],ints(q,z)])
        for j in range(3,i):
            T=zero()
            T[i][:3]=solve(A,[-at(f,y[j])for f in V]);T[i][j]=O
            U.append(T)
    assert len(U)==6
    def v(f):return [at(f,u)for u in y[:7]]
    im=ints(B,m);HH=[a+im*b for a,b in zip(db,v(D2))]
    def out(x):
        rows=[dotm(w,x)for w in W];h=rows[0]
        return [dot(w,v(B2))for w in rows]+[dot(h,v(B3)),dot(h,HH),
                                             dot(h,[(a-m)*v for a,v in zip(y[:7],db)])]
    target=[ints(mul(g,B2))for g in FP]+[ints(mul(F0,B3)),im*ints(mul(F0,D2)),Z]
    dd=out(DD); rhs=[a-z for a,z in zip(target,dd)]
    T=lists(*[out(A)for A in U])
    M=[[T[i][j]for j in SUBCOL]for i in SUBROW]
    a=solve(M,[rhs[i]for i in SUBROW]);b=solve(M,[-T[i][FR]for i in SUBROW])
    a.insert(FR,Z);b.insert(FR,O)
    u=[[z+sum(V[i][j]*c for V,c in zip(U,a))for j,z in enumerate(row)]for i,row in enumerate(DD)]
    vq=[[sum(V[i][j]*c for V,c in zip(U,b))for j in range(7)]for i in range(7)]
    hgate=dot(T[0],a)-rhs[0]
    def adj(g,A):
        return dot(dotm(W[g],A),HH)
    A1=adj(1,u)-im*ints(mul(FP[1],D2));B1=adj(1,vq)
    A2=adj(2,u)-im*ints(mul(FP[2],D2));BB2=adj(2,vq)
    assert nz(B1)
    th=-A1/B1
    GG=[[a+th*b for a,b in zip(row,tau)]for row,tau in zip(u,vq)]
    return [at(cf,z)for z in [z0,z1,z2]]+[hgate,A2+th*BB2],(y,lam,db,kap,q,GG,th,T,dt)
def jet(x):
    a,_=gate([D(v,ax(i,N))for i,v in enumerate(x)])
    return [v.v for v in a],[list(v.d)for v in a]
def inverse(A):
    return list(map(list,zip(*[solve(A,ax(i,len(A)))for i in range(len(A))])))
def wire(y):
    m,e=y.mid().man_exp();m,e=int(m),int(e)
    return [str(m<<e),'1']if e>=0 else [str(m),str(1<<(-e))]
def ticket():
    return Path(__file__).with_name('rankticket.json')
def make():
    XX=list(map(rat,['.16633853471282992','.6260878751881263','.06249822249785886','.7676404662365817','.9233827635747911']))
    for _ in range(6):
        f,M=jet(XX)
        d=solve(M,f)
        XX=[(a-b).mid()for a,b in zip(XX,d)]
    _,M=jet(XX);A=inverse(M)
    dat={'center':list(map(wire,XX)),'preconditioner':[list(map(wire,v))for v in A],
        'radius':['1',str(10**56)]}
    ticket().write_text(json.dumps(dat,indent=2)+'\n')
def check(verbose=True):
    d=json.loads(ticket().read_text());T=list(map(rat,d['center']))
    P=[list(map(rat,v))for v in d['preconditioner']]
    R=rat(d['radius']);assert R>0 and len(T)==N and len(P)==N and all(len(a)==N for a in P)
    Q=[a+arb(0,R)for a in T]
    f,_=gate(T);_,J=jet(Q)
    rr=max((abs(dot(v,f))/R).upper()for v in P)
    ss=max(sum(abs(arb(i==j)-dot(v,w))for j,w in enumerate(zip(*J))).upper()for i,v in enumerate(P))
    assert rr<rat('1e-80')and ss<rat('1e-24'),(rr,ss)
    _,z=gate(Q)
    y,L,d,k,q,G,t,T,dt=z
    assert abs(dt-d[2]).contains(0)
    assert all(v>rat('.018')for v in L)
    assert all(b-a>rat('.04')for a,b in zip(sorted(y),sorted(y)[1:]))
    assert all(abs(v)<rat('3')for row in G for v in row)
    if verbose:
        print('Exact five-dimensional rank-first root: scaled displacement <1e-80, derivative defect <1e-24.')
        print('All scalar masses >.018, clocks separated >.04, all effective taps <3.')
    return Q,z
if __name__=='__main__':
    import sys
    if len(sys.argv)>1 and sys.argv[1]=='make':make()
    check()
