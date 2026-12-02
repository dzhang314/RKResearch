
from flint import fmpq_mpoly_ctx
from itertools import permutations,combinations
from math import prod
from sys import argv
from json import dumps
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
C=fmpq_mpoly_ctx.get(("a","b","x","u"))
ar,br,xr,ur=C.gens()
class Rat:
    __slots__=('n','d')
    def __init__(self, n=0,d=1):
        if isinstance(n,Rat):
            assert d==1; self.n,self.d=n.n,n.d; return
        n,d=(C.constant(x) if isinstance(x,int) else x for x in (n,d))
        assert d
        if not n:
            self.n,self.d=C.constant(0),C.constant(1);return
        g=n.gcd(d)
        n,d=n//g,d//g
        a=d.leading_coefficient()
        self.n,self.d=n/a,d/a
    def __neg__(self):return Rat(-self.n,self.d)
    def __add__(self,b):
        b=Rat(b)
        return Rat(self.n*b.d+self.d*b.n,self.d*b.d)
    __radd__=__add__
    def __sub__(self,b):return self+-Rat(b)
    def __rsub__(self,b):return Rat(b)+-self
    def __mul__(self,b):
        b=Rat(b);return Rat(self.n*b.n,self.d*b.d)
    __rmul__=__mul__
    def __truediv__(self,b):
        b=Rat(b);return Rat(self.n*b.d,self.d*b.n)
    def __rtruediv__(self,b):return Rat(b)/self
    def __pow__(self,k):return Rat(self.n**k,self.d**k)
    def __eq__(self,b):
        b=Rat(b);return self.n==b.n and self.d==b.d
    def __bool__(self):return bool(self.n)
def poly_hull(nodes):
    a=[Rat(0),Rat(1)]
    for t in nodes:
        b=[Rat(0)]*(len(a)+1)
        for i,w in enumerate(a):
            b[i]-=w*t;b[i+1]+=w
        a=b
    return a
def av(a,x,k=0):
    return sum(w*x**(i+k+1)/(i+k+1) for i,w in enumerate(a))
def row(ts,rhs):
    if direct:
        n=len(ts)
        M=[[t**k for t in ts]+[v] for k,v in enumerate(rhs,1)]
        for i in range(n):
            for j in range(i+1,n):
                w=M[j][i]/M[i][i]
                for k in range(i+1,n+1):M[j][k]-=w*M[i][k]
        ans=[Rat(0)]*n
        for i in range(n-1,-1,-1):
            ans[i]=(M[i][-1]-sum(M[i][j]*ans[j] for j in range(i+1,n)))/M[i][i]
        return tuple(ans)
    out=[]
    for t in ts:
        q=poly_hull(tuple(r for r in ts if r!=t))
        out.append(sum(w*v for w,v in zip(q[1:],rhs))/prod(t-r for r in ts if r!=t)/t)
    return tuple(out)
def fit(ts,vs,x):
    if direct:
        dd=list(vs)
        for i in range(1,len(ts)):
            for j in range(len(ts)-1,i-1,-1):dd[j]=(dd[j]-dd[j-1])/(ts[j]-ts[j-i])
        val=dd[-1]
        for i in range(len(ts)-2,-1,-1):val=val*(x-ts[i])+dd[i]
        return val
    return sum(w*prod((x-r)/(t-r) for r in ts if r!=t) for t,w in zip(ts,vs))

def data(q,s,z,x):
    P=Rat(1);Q=q
    T=-q*(q+1)/(q*q-4*q+1)
    S=s
    ts=(P,Q,T,S)
    e=P**3/6
    U=Q**3*(Q-2*P)*(x-P)/(6*(Q-x)*(2*Q-P))
    t=(Q**3/6-U)/(P*(Q-P)); delta=Q/2-P*t/Q
    L=lambda w:3*P/2+(w-P)*(Q-P/2)/(x-P)
    H=lambda w:fit((P,Q),(P/2,delta+t*e/U),w)
    gh=row((P,Q),(Rat(0),Rat(1)))
    K=lambda w:fit((P,Q,x),(P**2/2,delta*Q+t*P*e/U,
                          x*H(x)+sum(d*(v-x)*r for d,v,r in zip((e,U),(P,Q),gh))),w)
    L5=lambda w:fit((P,Q,x),(9*P**2/5,(t*P**4+delta*Q**4-Q**5/5)/U,P*P+P*Q+Q*Q),w)
    s1=P+Q+T;s2=P*Q+P*T+Q*T
    J=lambda w:L5(w)-s1*L(w)+s2
    V=-av(poly_hull((P,Q,T)),T)/J(T)
    Tr=row((P,Q,T),(T*T/2,T**3/3+V,T**4/4+V*L(T)))
    rows=((P/2,), (t,delta),Tr)
    ds=(e,U,V)
    g=row(ts,(Rat(0),Rat(1),L(z),L5(z)))
    pairL=sum(v**5*r for v,r in zip(ts,g))
    inds=[i for i,v in enumerate(ts[:3]) if v!=z]
    lh=tuple((sum(v**5*r for v,r in zip(ts,tt))-ts[i]**6/6)/ds[i]
                   for i,tt in enumerate(rows) if i in inds)
    loc=(z,x)+tuple(ts[i] for i in inds)
    L6s=fit(loc,(pairL,sum(v**5*r for v,r in zip(ts,gh)))+lh,S)
    e1=sum(ts); e2=sum(u*v for u,v in combinations(ts,2)); e3=sum(u*v*w for u,v,w in combinations(ts,3))
    J3=L6s-e1*L5(S)+e2*L(S)-e3
    W=-av(poly_hull(ts),S)/J3
    ds=ds+(W,)
    taps=row(ts,(S*S/2,S**3/3+W,S**4/4+W*L(S),S**5/5+W*L5(S)))
    A=sum(d*(v-x)*r for d,v,r in zip(ds,ts,taps))-W*(K(S)-x*H(S))
    return A, V, W

q,s,x=map(Rat,(ar,br,xr))
rr=-q*(q+1)/(q*q-4*q+1)
def record(f):
    assert not f.is_zero() and f.degrees()[2:]==(0,0)
    return tuple((int(i),int(j),int(c.numerator),int(c.denominator))
                 for (i,j,k,l),c in sorted(f.to_dict().items()))
out=[]
for z in (Rat(1),q,rr):
    A,V,W=data(q,s,z,x)
    c=A/(x-1)
    out.append((record(c.n),record(c.d)))
print(dumps(out,separators=(',',':')))

