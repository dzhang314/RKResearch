#!/usr/bin/env python3
"""Algebraic hidden-head chronology; all arithmetic here exact."""
from functools import lru_cache
from math import lcm, prod
from itertools import product
import pathlib,sys
import sympy as s
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent.parent/'strict-sdirk7-eight-real-visible-ghost'))
from causal import profile,adv,cross,z,u,v
al,be,X=s.symbols('alpha beta X')
ha=al**3-12*al**2+12*al+32
A=al**2-8*al-8
C=-6*al**2+42*al+48
D=3*al**2-18*al-24
BI=be**2+C*be+s.rem(A*D,ha,al)
BAS=[1,al,al**2,be,al*be,al**2*be]
def red(E):
    a=s.rem(s.expand(E),BI,be)
    p=s.Poly(a,be)
    return s.expand(sum(s.rem(c,ha,al)*be**i for (i,),c in p.terms()))
def coeffs(p, ts=(z,v),EXACT=True):
    E=s.Poly(red(p),*ts,be,al,domain=s.QQ)
    out={}
    for ix,q in E.terms():
        if q==0:continue
        out.setdefault(ix[:-2],[0]*6)[ix[-2]*3+ix[-1]]=q
    if not EXACT:return out
    N=lcm(*(int(c.q) if c else 1 for a in out.values() for c in a))
    return {a:tuple(int(N*c) for c in cs) for a,cs in out.items()}
MTAB=[[next(iter(coeffs(a*b,ts=()).values())) for b in BAS] for a in BAS]
class Ring:
    def __init__(self,p=0):
        self.p=p; self.zero=self.base(0); self.one=self.base(1)
    def base(self,t):return (t%self.p if self.p else t,0,0,0,0,0)
    def norm(self,a):
        if self.p:return tuple(x%self.p for x in a)
        return tuple(a)
    def add(self,a,b):return self.norm([x+y for x,y in zip(a,b)])
    def sub(self,a,b):return self.norm([x-y for x,y in zip(a,b)])
    def smul(self,a,k):return self.norm([x*k for x in a])
    def mul(self,a,b):
        c=[0]*6
        for i,aa in enumerate(a):
            if not aa:continue
            for j,bb in enumerate(b):
                if not bb:continue
                d=aa*bb
                for k,h in enumerate(MTAB[i][j]):
                    if h:c[k]+=h*d
        return self.norm(c)
    def power(self,a,e):
        C=self.one
        while e:
            if e&1:C=self.mul(a,C)
            a=self.mul(a,a);e>>=1
        return C
    @lru_cache(None)
    def inv(self,a):
        assert self.p and a!=self.zero
        return self.power(a,self.p**6-2)
    def isfield(self):
        assert self.p>=5
        if any((a**3-12*a*a+12*a+32)%self.p==0 for a in range(self.p)):
            return False
        delta=next(iter(coeffs(C**2-4*A*D,ts=()).values()))
        return self.power(self.norm(delta),(self.p**3-1)//2)==self.base(-1)
    def trim(self,P):
        while P and P[-1]==self.zero:P.pop()
        return P
    def gcd(self,P,Q):
        P,Q=self.trim(list(P)),self.trim(list(Q))
        while Q:
            iq=self.inv(Q[-1])
            while P and len(P)>=len(Q):
                fac=self.mul(P[-1],iq); h=len(P)-len(Q)
                for i,a in enumerate(Q):
                    P[i+h]=self.sub(P[i+h],self.mul(fac,a))
                P=self.trim(P)
            P,Q=Q,P
        if not P:return []
        i=self.inv(P[-1])
        return [self.mul(a,i) for a in P]
@lru_cache(None)
def models(k):
    H=profile('A',u)
    K=(1+v,-2-v,s.Integer(1)) if k=='G' else profile(k,v)
    F,G=adv(H),adv(K)
    T,L,M=cross(H,G),cross(H,G,1),cross(F,K,1)
    S0,S1,S2=(cross(H,K,j) for j in range(3))
    Q=cross(F,G)
    C1=A*z*L-be*T
    C2=A*z*(T*S2-M*S1)-be*(T*S1-M*S0)
    return tuple(coef0(E.subs(u,al/4)) for E in (Q,C1,C2))
def coef0(p):
    c=coeffs(p)
    j=min(i for i,k in c)
    return {(i-j,k):a for (i,k),a in c.items()}
def deg(P,j):return max(ix[j] for ix in P)
def evalto_v(K,P,x):
    out=[K.zero]*(1+deg(P,1))
    for (i,j),a in P.items():
        out[j]=K.add(out[j],K.smul(a,pow(x,i,K.p)))
    return out
def sylv(K,pp,qq):
    m,n=len(pp)-1,len(qq)-1
    S=[[K.zero]*(m+n) for _ in range(m+n)]
    for i in range(n):
        for j,a in enumerate(pp):S[i+j][i]=a
    for i in range(m):
        for j,a in enumerate(qq):S[i+j][i+n]=a
    return S
def detmod(K,S):
    n=len(S)
    d=K.one
    for j in range(n):
        k=next((l for l in range(j,n) if S[l][j]!=K.zero),None)
        if k is None:return K.zero
        if j!=k:
            d=K.smul(d,-1);S[j],S[k]=S[k],S[j]
        x=S[j][j]
        d=K.mul(d,x)
        ix=K.inv(x)
        for i in range(j+1,n):
            if S[i][j]==K.zero:continue
            a=K.mul(S[i][j],ix)
            for h in range(j+1,n): S[i][h]=K.sub(S[i][h],K.mul(a,S[j][h]))
    return d
def interpolate(K,y):
    # Newton on the consecutive prime-subfield nodes 0,1,...,d.
    P=[K.zero]*len(y)
    xpoly=[1]
    for i in range(len(y)):
        f=K.smul(y[0],pow(prod(range(1,i+1)),-1,K.p))
        for j,w in enumerate(xpoly):P[j]=K.add(P[j],K.smul(f,w))
        zpoly=[0]+xpoly
        for j,w in enumerate(xpoly):zpoly[j]=(zpoly[j]-i*w)%K.p
        xpoly=zpoly
        y=[K.sub(b,a) for a,b in zip(y,y[1:])]
    return K.trim(P)
def resmod(K,P,Q):
    m,n=deg(P,1),deg(Q,1)
    L=m*deg(Q,0)+n*deg(P,0)
    print('degree bound', L, flush=True)
    assert K.p>L
    return interpolate(K,[detmod(K,sylv(K,evalto_v(K,P,i),evalto_v(K,Q,i))) for i in range(L+1)])
def order(P):
    return next(i for i,a in enumerate(P) if any(a))
def shape(E):
    return [{i:a for (i,k),a in E.items() if j==k} for j in range(deg(E,1)+1)]

def det_trunc(K,S,cap):
    """Exact determinant mod z^(cap+1), by signed column/subset expansion."""
    n=len(S)
    D={0:{0:K.one}}
    for j in range(n):
        N={}
        for mask,R in D.items():
            for i in range(n):
                f=S[i][j]
                if mask>>i&1 or not isinstance(f,dict) or not f:continue
                sign=(-1)**((mask>>(i+1)).bit_count())
                T=N.setdefault(mask|(1<<i),{})
                for k,a in R.items():
                    for l,b in f.items():
                        if k+l>cap:continue
                        x=K.mul(a,b)
                        add=K.add if sign==1 else K.sub
                        c=add(T.get(k+l,K.zero),x)
                        if any(c):T[k+l]=c
                        else:T.pop(k+l,None)
        D={M:P for M,P in N.items() if P}
    return D.get((1<<n)-1,{})

def exact_edges(P,Q,minexpo,maxexpo,modres,p):
    """Both z end exponents are exact, including all cancellation layers."""
    K=Ring()
    m,n=deg(P,1),deg(Q,1)
    L=m*deg(Q,0)+n*deg(P,0)
    G=det_trunc(K,sylv(K,shape(P),shape(Q)),minexpo)
    assert set(G)=={minexpo}
    assert tuple(x%p for x in G[minexpo])==modres[minexpo]
    def rev(E):
        e=deg(E,0)
        return {(e-i,j):a for (i,j),a in E.items()}
    H=det_trunc(K,sylv(K,shape(rev(P)),shape(rev(Q))),L-maxexpo)
    assert set(H)=={L-maxexpo}
    assert tuple(x%p for x in H[L-maxexpo])==modres[maxexpo]
    def height(P):
        return max(abs(a).bit_length() for a in P)
    return height(G[minexpo]),height(H[L-maxexpo])

def local_check():
    W=(u-1)+(2-u)*X
    U=(X-1)*(X-1-u)
    y=1+2*u
    J=lambda P:s.integrate(P,X) # expressions here have zero integration constant
    E=W.subs(X,y)*(J(U)-U)-U.subs(X,y)*(J(W)-W)
    F=-(2*u**2*X**2-12*u*u*X+6*u*u-4*u*X**2+21*u*X-9*u-X**2+6*X-3)/3
    assert s.rem(s.expand(E-(X-y)*F),4*u**3-12*u*u+3*u+2,u)==0
def bezout(K,p,q):
    a,b=list(p),list(q)
    U0,U1,V0,V1=[K.one],[],[],[K.one]
    def scale_poly(P,x,j=0):return [K.zero]*j+[K.mul(a,x) for a in P]
    def add(P,Q,sub=False):
        n=max(len(P),len(Q))
        P=list(P)+[K.zero]*(n-len(P));Q=list(Q)+[K.zero]*(n-len(Q))
        f=K.sub if sub else K.add
        return K.trim([f(x,y) for x,y in zip(P,Q)])
    while b:
        inv=K.inv(b[-1])
        while a and len(a)>=len(b):
            j=len(a)-len(b);x=K.mul(a[-1],inv)
            a=add(a,scale_poly(b,x,j),True)
            U0=add(U0,scale_poly(U1,x,j),True)
            V0=add(V0,scale_poly(V1,x,j),True)
        a,b=b,a
        U0,U1=U1,U0
        V0,V1=V1,V0
    assert len(a)==1
    U=scale_poly(U0,K.inv(a[0]))
    V=scale_poly(V0,K.inv(a[0]))
    def times(P,Q):
        r=[]
        for j,x in enumerate(Q):r=add(r,scale_poly(P,x,j))
        return r
    assert add(times(U,p),times(V,q))==[K.one]
    return U,V

def clone_check():
    a=s.symbols('a')
    k=1+2*u-u*u
    h=4*u**3-12*u*u+3*u+2
    b=1+u;y=1+2*u
    M=s.Matrix([[1,1,1,0],[2,2*b,2*y,-1],[k,k*k,0,-(a-1)],
             [3*k,3*k*b*b,3*k*y*y,-(k*(a+1)+a-1)]])
    assert s.resultant(h,M.det().subs(a,1),u)==-3612672
    assert s.resultant(h,M.det().subs(a,b),u)==10273536

def lean_list(P):
    if isinstance(P,int):return str(P)
    return '['+', '.join(lean_list(x) for x in P)+']'

def run():
    local_check()
    clone_check()
    p=101
    K=Ring(p)
    assert s.isprime(p) and K.isfield()
    assert MTAB[5][5]==(924672, 428160, -310848, -74496, -35616, 24096)
    P,Q,_=models('Z')
    assert (deg(P,0),deg(Q,0),deg(P,1),deg(Q,1))==(6,6,0,0)
    H,I=([K.norm(E.get((j,0),K.zero)) for j in range(7)] for E in (P,Q))
    assert all(any(V[-1]) for V in (H,I))
    assert detmod(K,sylv(K,H,I))!=K.zero
    print('AZ: exact and residue degrees (6,6), Sylvester nonzero',flush=True)
    yield 'AZ',H,I,*bezout(K,H,I)

    P,Q,R=models('A')
    assert tuple((deg(F,0),deg(F,1)) for F in (P,Q,R))==((6,3),(6,3),(8,6))
    V,W=resmod(K,P,Q),resmod(K,P,R)
    assert (order(V),len(V)-1,order(W),len(W)-1)==(8,29,10,52)
    h1=exact_edges(P,Q,8,29,V,p); h2=exact_edges(P,R,10,52,W,p)
    print(f'AA: exact z supports [8,29], [10,52]; edge bit heights {h1}, {h2}',flush=True)
    V,W=V[8:],W[10:]
    assert len(K.gcd(V,W))==1
    yield 'AA',V,W,*bezout(K,V,W)

    P,Q,_=models('G')
    J=coef0(v**3-4*v*v-v+2)
    assert tuple((deg(F,0),deg(F,1)) for F in (P,Q,J))==((6,1),(6,1),(0,3))
    V,W=resmod(K,P,J),resmod(K,Q,J)
    assert (order(V),len(V)-1,order(W),len(W)-1)==(0,18,0,18)
    h1=exact_edges(P,J,0,18,V,p); h2=exact_edges(Q,J,0,18,W,p)
    print(f'AG: exact z supports [0,18], [0,18]; edge bit heights {h1}, {h2}',flush=True)
    assert len(K.gcd(V,W))==1
    yield 'AG',V,W,*bezout(K,V,W)

if __name__=='__main__':
    import argparse,resource,time
    ap=argparse.ArgumentParser()
    ap.add_argument('--lean-data')
    args=ap.parse_args()
    tic=time.monotonic()
    data=list(run())
    if args.lean_data:
        out=["module", "", "public import HiddenHeadScalar", "", "@[expose] public section", "namespace SDIRK7HiddenHead",
             "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
        for n,U,V,F,G in data:
            out.append(f"def data{n} : Receipt := ⟨{', '.join(lean_list(W) for W in (U,V,F,G))}⟩")
            out.append(f"theorem checked{n}Data : wellformed data{n} = true := by decide +kernel")
            limit=max(len(U)+len(F),len(V)+len(G))
            for j in range(0,limit,3):
                m=min(3,limit-j)
                out.append(f"theorem checked{n}At{j} : checkRange data{n} {j} {m} = true := by decide +kernel")
            out.append(f"#print axioms checked{n}At0")
        out.append("end SDIRK7HiddenHead")
        pathlib.Path(args.lean_data).write_text('\n'.join(out)+'\n')
    print(f'all checked; {time.monotonic()-tic:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KB peak')
