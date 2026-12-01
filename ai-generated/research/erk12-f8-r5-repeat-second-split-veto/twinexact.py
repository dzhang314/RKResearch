"""Exact root definitions and outward rational-preconditioned fixed-point check."""
from pathlib import Path
from fractions import Fraction
import json
from flint import arb,ctx,fmpq
ctx.prec=576
Z,O=arb(0),arb(1)
P=O/2
N=2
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
B=pl([Z,r,m]);F=pl([Z,m,m/2])
D2=[v/(m*(m-r))for v in pl([Z,r])]
def ints(f,x=O):return at(prim(f),x)
def sqrt(x):
    v=val(x);assert v>0
    q=v.sqrt()
    return D(q,(a/(2*q)for a in x.d))if isinstance(x,D)else q
def second(p):
    u=p/m;a=-24+60*u-36*u*u
    b=24-23*u-44*u*u+45*u**3;c=-36*u+79*u*u-45*u**3
    assert val(a)<0
    return m*(-b-sqrt(b*b-4*a*c))/(2*a)
def gate(p,t):
    s=second(p)
    IQ=[v/5 for v in pl([Z,Z,p,m,m])]
    q=[i*v for i,v in enumerate(IQ)if i]
    dp=-ints(B,p)
    gam=at(IQ,s)/at(q,p);ds=gam*at(B,p)-ints(B,s)
    k=-ints(F,p)/((p-m)*dp)
    u,w,dt=solve([[at(B,p),at(B,s),-O],[at(F,p),at(F,s),-k*(t-m)],
                  [at(q,p),at(q,s),Z]],[ints(B,t),ints(F,t),ints(q,t)])
    y0=[p,s,t,r,m]
    P=mul(J,pl(y0))
    M=[ints([Z]*i+P)for i in range(5)]
    a,b=solve([[M[0],M[1]],[M[1],M[2]]],[-M[2],-M[3]])
    Q=[a,b,O]
    HP,Ht=[ints(mul(mul(J,pl(y0[:i]+y0[i+1:])),Q))for i in (0,2)]
    return [dot(Q,M[2:]),dt*Ht-dp*HP],(p,s,t,Q,dp,ds,dt,k,q,gam,u,w)
def jet(a):
    x=[D(z,ax(i,N))for i,z in enumerate(a)]
    r,_=gate(*x)
    return [v.v for v in r],[list(v.d)for v in r]
def inverse(A):
    return list(map(list,zip(*[solve(A,ax(i,len(A)))for i in range(len(A))])))
def wire(y):
    n,e=y.mid().man_exp();n,e=int(n),int(e)
    return [str(n<<e),'1']if e>=0 else [str(n),str(1<<(-e))]
def ticket():return Path(__file__).with_name('twinticket.json')
def make():
    X=list(map(rat,['.583263480295245','.08062806827220363']))
    for _ in range(6):
        A,D=jet(X);u=solve(D,A)
        X=[(x-y).mid()for x,y in zip(X,u)]
    _,J=jet(X)
    B=inverse(J)
    text={'center':list(map(wire,X)),'preconditioner':[list(map(wire,v))for v in B],
          'radius':['1',str(10**55)]}
    ticket().write_text(json.dumps(text,indent=2)+'\n')
def check():
    tk=json.loads(ticket().read_text())
    X=list(map(rat,tk['center']));P=[list(map(rat,a))for a in tk['preconditioner']]
    R=rat(tk['radius'])
    box=[x+arb(0,R)for x in X]
    f,_=gate(*X);_,J=jet(box)
    rr=max((abs(dot(a,f))/R).upper()for a in P)
    cc=max(sum(abs(arb(i==j)-dot(a,b))for j,b in enumerate(zip(*J))).upper()
                               for i,a in enumerate(P))
    assert rr<rat('1e-85') and cc<rat('1e-29'),(rr,cc)
    _,Dat=gate(*box)
    p,s,t,Q,dp,ds,dt,k,q,gam,u,w=Dat
    gap=sqrt(Q[1]*Q[1]-4*Q[0]);z0=(-Q[1]-gap)/2;z1=(-Q[1]+gap)/2
    y=[p,s,t,r,z0,z1,m,Z,O]
    T=cardinal(y)
    assert all(a>rat('.022')for a in T)
    assert all(b-a>rat('.022')for a,b in zip(sorted(y),sorted(y)[1:]))
    Ns=y[:6]
    W=[1/(a*at(K,z)*prod(z-v for j,v in enumerate(Ns)if i!=j))
          for i,(a,z) in enumerate(zip(T,Ns))]
    d=[v*dp/W[0]for v in W]
    assert (d[2]-dt).contains(0)
    twin=2*d[1]-ds
    DEL=twin-ds
    assert rat('-.4393')<DEL<rat('-.4392')
    Qh=[pl([Z,m])]
    P0=Qh+[([Z]*i+Qh[0])for i in range(1,5)]
    R=[]
    for l,a,b in [(3,'4.736e-6','4.738e-6'),(4,'8.212e-6','8.215e-6'),(5,'2.543e-5','2.544e-5')]:
        S=[z for j,z in enumerate(Ns)if j!=l]
        C=solve([[at(f,z)for z in S]for f in P0],[ints(mul(f,F0))for f in P0])
        C.insert(l,Z)
        A2=dot(C,[at(D2,z)for z in Ns])-ints(mul(F0,D2))
        E=dot(C,[(x-s)*v for x,v in zip(Ns,d)])-(s-m)*A2*ints(B,m)
        assert rat(a)<E<rat(b)
        R.append(E)
    # Materialize a true strict scalar reverse matrix on all seven actual sites.
    # Put s' fifth, the next-to-last receiver at r, and the last receiver at z1.
    Y=[p,s,t,z0,s,r,z1]; L=[T[0],T[1]/2,T[2],T[4],T[1]/2,T[3],T[5]]
    dd=[d[0],ds,d[2],d[4],twin,d[3],d[5]]
    A=[[Z]*7 for _ in range(7)];A[1][0]=gam;A[2][:2]=[u,w]
    S=[B,F,q]
    E=[[at(f,z)for z in Y[:3]]for f in S]
    for i in range(3,7):
        z=Y[i]
        b=[ints(B,z)+dd[i],ints(F,z)+k*(z-m)*dd[i],ints(q,z)]
        if i==6:
            A[i][5]=O
            b=[v-at(f,Y[5])for v,f in zip(b,S)]
        A[i][:3]=solve(E,b)
    for i,y0 in enumerate(Y):
        for f,dd0 in zip(S,[dd[i],k*(y0-m)*dd[i],Z]):
            assert (dot(A[i],[at(f,v)for v in Y])-ints(f,y0)-dd0).contains(0)
    HH=[w*at(K,z)for w,z in zip(L,Y)]
    c=[dot(HH,u)for u in zip(*A)]
    assert c[-1].is_zero() and nz(c[-2])
    # On this raw profile the true final double-unary derivative of the
    # h-preserving two-output swap is C_h,penultimate times the twin contrast.
    derivative=c[-2]*DEL
    assert nz(derivative)
    print('Exact positive repeated-s mesh: displacement <1e-85, contraction <1e-29, all actual masses >.022.')
    print('Genuinely distinct B responses on actual equal-clock rows:',DEL.str(14),
          '; unopposed h-only double-unary derivative',derivative.str(12))
    print('The split-independent true h residual strictly fails for all three possible last labels:',
                                                              *(z.str(13)for z in R))
    return Y,L,A,dd,R
if __name__=='__main__':
    import sys
    if len(sys.argv)>1 and sys.argv[1]=='make':make()
    check()
