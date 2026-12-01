"""Exact root definitions and outward rational-preconditioned fixed-point check."""
from pathlib import Path
from fractions import Fraction
import json
from flint import arb,ctx,fmpq
ctx.prec=576
Z,O=arb(0),arb(1)
P=O/2
N=6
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
r=O/3
m=O/2
J=[Z,O,-O]
F0=[v/2 for v in mul(J,J)]
B=pl([Z,r,m])
D2=[v/(m*(m-r))for v in pl([Z,r])]
Bri=at(prim(B),m)
Q2=mul(F0,D2)
Qh=mul(F0,[Z,-m,O])
def root_poly(a,b):
    return [b/5+5*a/33+2*O/11,-3*b/5-13*O/33,
          -b/3-10*a/11-10*O/33,b,a,O]
def idx_data(a,b,z,pidx=0):
    d=[(O+w)/2 for w in z]
    y=[Z]+d+[r,m,O]
    lam=cardinal(y)
    C=[]
    for i,t in enumerate(d):
        pol=pl(d[:i]+d[i+1:])
        den=at(pol,t)*t*(t-m);assert nz(den)
        C.append(at(prim(mul(Qh,pol)),O)/den)
    V=[]
    ymid=d+[r]
    for i,t in enumerate(ymid):
        w=lam[i+1]
        den=w*t*(1-t)*(2*t-1)*prod(t-u for j,u in enumerate(ymid)if j!=i)
        assert nz(den)
        V.append(1/den)
    q=d[pidx];pway=-at(prim(B),q)/V[pidx]
    db=[pway*v for v in V]
    A2=dot(C,[at(D2,t)for t in d])-at(prim(Q2),O)
    gate=A2*Bri+dot(C,db[:5])
    return gate,(d,lam,C,A2,db)
def dmap(x):
    u=[D(t,ax(i,N))for i,t in enumerate(x)]
    f,data_=data(u)
    return [a.v for a in f],[list(a.d)for a in f]
def data(x):
    b,*z=x
    poly=root_poly(Z,b)
    gate,dat=idx_data(Z,b,z)
    return [at(poly,v)for v in z]+[gate],dat
def inverse(A):
    return list(map(list,zip(*[solve(A,ax(i,len(A)))for i in range(len(A))])))
def wire(x):
    m,e=x.mid().man_exp();m,e=int(m),int(e)
    return [str(m<<e), '1']if e>=0 else [str(m),str(1<<(-e))]
def ticket():
    return Path(__file__).with_name('ticket.json')
def make():
    x=list(map(rat,['-.962943902663813','-.8400161228061954','-.5364002230729804','.059337551455900174','.4829456913620065','.8341331030612688']))
    for _ in range(6):
        f,M=dmap(x); dx=solve(M,f)
        x=[(a-b).mid()for a,b in zip(x,dx)]
    _,M=dmap(x)
    B=inverse(M)
    tk={'center':list(map(wire,x)),'preconditioner':[list(map(wire,row))for row in B],
        'radius':['1',str(10**55)]}
    ticket().write_text(json.dumps(tk,indent=2)+'\n')
def check(verbose=True):
    t=json.loads(ticket().read_text())
    x=list(map(rat,t['center']));R=rat(t['radius'])
    P=[list(map(rat,row))for row in t['preconditioner']]
    assert len(x)==N and len(P)==N and all(len(v)==N for v in P)
    X=[a+arb(0,R)for a in x]
    f,_=data(x); _,M=dmap(X)
    res=max((abs(dot(u,f))/R).upper()for u in P)
    con=max(sum(abs(arb(i==j)-dot(u,a))for j,a in enumerate(zip(*M))).upper()
                                    for i,u in enumerate(P))
    assert res<rat('1e-110') and con<rat('1e-40'),(res,con)
    _,dat=data(X)
    d,ww,C,A2,db=dat
    assert all(x>rat('.02')for x in ww)
    assert all(v-u>rat('.025')for u,v in zip([Z]+sorted(d+[r,m]),sorted(d+[r,m])+[O]))
    assert rat('-.009524')<A2<rat('-.009523')
    if verbose:
        print('Six-dimensional exact enclosure, all nine scalar masses > .02; A2 in (-.009524,-.009523).')
        print('Fixed Jacobi quotient q4=0; preconditioned displacement < 1e-110; contraction < 1e-40.')
    return X,dat
if __name__=='__main__':
    import sys
    if len(sys.argv)>1 and sys.argv[1]=='make':make()
    check()
