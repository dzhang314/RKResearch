"""Exact rational elimination, quotient-field certificates and isolated real mesh."""
from fractions import Fraction
from flint import fmpq,fmpq_poly,arb,ctx
from u_zero import std
from polys import ar,sum_poly
from itertools import combinations,permutations
from math import prod
import sympy as sy

def Q(x=0,y=1):
    a=Fraction(str(x).strip("()"))/Fraction(str(y).strip("()"))
    return fmpq(a.numerator,a.denominator)
def QA(x=0,y=1):
    a=Fraction(str(x).strip("()"))/Fraction(str(y).strip("()"))
    return arb(a.numerator)/arb(a.denominator)
def determinant(M):
    n=len(M);out=0
    for p in permutations(range(n)):
        sg=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        out+=sg*prod(M[i][p[i]] for i in range(n))
    return out
def solve(M,b):
    A=[list(row)+[v]for row,v in zip(M,b)]
    for i in range(len(A)):
        j=next(j for j in range(i,len(A))if A[j][i]!=0)
        A[i],A[j]=A[j],A[i];v=A[i][i]
        A[i]=[q/v for q in A[i]]
        for j in range(len(A)):
            if j!=i:
                v=A[j][i];A[j]=[x-v*y for x,y in zip(A[j],A[i])]
    return [row[-1]for row in A]
def dot(a,b):
    return sum(v*w for v,w in zip(a,b))
def cross(A,B):
    return [A[1]*B[2]-A[2]*B[1], A[2]*B[0]-A[0]*B[2], A[0]*B[1]-A[1]*B[0]]
def config(F,p0=Q(1,4),u0=Q(6,5)):
    mul,lp,nd,ev,ip,J,dv=ar(F)
    z,o,p,s,u=F(0),F(1),F(p0),F(2,5),F(u0)
    assert u==F(2,3) or u==F(6,5)
    t=-(36*p+19)/(8*p) if u==F(2,3) else (36*p+55)/(40*p)
    d=std(p,s,u,F)
    q,jq,E,S=d['q'],d['jq'],d['E'],d['RS']
    assert d['jzero']==0 and any(E)
    assert ev(d['d'],t)==0
    X0=[ev(f,t)for f in jq]
    S0=[ev(f,t)for f in S]
    vt,eta=solve([[X0[i],-E[i]]for i in (1,2)],[S0[i]for i in (1,2)])
    assert [vt*x-eta*e for x,e in zip(X0,E)]==S0
    L,lin=d['L'],d['lin'];dp,ds=d['df'][:2]
    dx=[ev(q[0],t),ev(q[1],t)+4*L(t)/vt,ev(q[2],t)-(1-p*t)/vt]
    assert dx[0]!=0
    jj=[[v/p**j for j,v in enumerate(h)] for h in jq]
    Ri=[lp(jj[i],jj[0],-dx[i]/dx[0])for i in (1,2)]
    ps=[p*p0 for p0 in [o,s,u,t]]
    EF=nd(ps)
    ES=[nd(x for j,x in enumerate(ps)if i!=j)for i in (0,1,3)]
    KA=nd([z,o])
    def row(r):
        B=[[],[],[],[],[]]
        for h in range(5):
            g0,g1,gt=[J(mul(mul(g,KA),[-r,o]),h)for g in ES]
            A0,A1=g0*dp/(1-p),g1*ds/(1-p*s)
            B[0].append(J(mul(Ri[0],KA),h))
            B[1].append(J(mul(Ri[1],KA),h))
            B[2].append(J(mul(mul(EF,KA),[-r,o]),h))
            B[3].append(lin(A0,A1,u))
            B[4].append(gt-vt*lin(A0,A1,t))
        return B
    return dict(p=p,s=s,u=u,t=t,tau=o/p,vt=vt,eta=eta,L=L,lin=lin,dp=dp,ds=ds,dx=dx,jj=jj,q=q,jq=jq,
        row=row,EF=EF,KA=KA,ps=ps,E=E)

def rational_eliminant():
    c=config(Q)
    T=fmpq_poly([0,1]);D=fmpq_poly()
    for i in range(4):
        D+=determinant(c['row'](Q(i)))*prod((T-j)/(i-j)for j in range(4)if i!=j)
    assert all(D(i)==determinant(c['row'](Q(i)))for i in (-1,4,5))
    assert D.degree()==3
    U=D/D.leading_coefficient()
    sp=sy.Poly.from_list(list(reversed([sy.Rational(str(v))for v in U])),sy.Symbol('r'))
    assert sp.is_irreducible
    assert len(sp.intervals())==1
    return U,sp

def quotient(M):
    class K:
        __slots__=('v',)
        def __init__(self,x=0,y=1):
            self.v=x.v if isinstance(x,K) else x%M if isinstance(x,fmpq_poly) else fmpq_poly([Q(x,y)])
        def __add__(self,b):return K(self.v+K(b).v)
        __radd__=__add__
        def __neg__(self):return K(-self.v)
        def __sub__(self,b):return self+-K(b)
        def __rsub__(self,b):return K(b)+-self
        def __mul__(self,b):return K(self.v*K(b).v)
        __rmul__=__mul__
        def __truediv__(self,b):
            g,s,_=K(b).v.xgcd(M)
            assert g==fmpq_poly([1]),(self,b,g)
            return K(self.v*s)
        def __rtruediv__(self,b):return K(b)/self
        def __eq__(self,b):return self.v==K(b).v
        def __bool__(self):return not self.v.is_zero()
        def __pow__(self,p):
            if p<0:return (1/self)**(-p)
            out=K(1);x=self
            while p:
                if p%2:out*=x
                x*=x;p//=2
            return out
        def __repr__(self):return repr(self.v)
    return K

def mesh(F,r):
    c=config(F)
    B=c['row'](r)
    # Use the first four rows; full residual checked independently.
    W=solve([h[:4]for h in B[:4]],[-h[4]for h in B[:4]])+[F(1)]
    assert all(dot(v,W)==0 for v in B)
    piv=determinant([h[:4]for h in B[:4]])
    assert piv!=0
    mul,lp,nd,ev,ip,J,dv=ar(F)
    K,W0=c['KA'],mul(c['KA'],W)
    ys=[*c['ps'],r]
    g=[J(mul(nd(x for j,x in enumerate(ys)if i!=j),W0)) for i in range(5)]
    assert all(g)
    p,s,u,t,tau,vt,eta=[c[x] for x in ('p','s','u','t','tau','vt','eta')]
    d0=g[0]*c['dp']/(1-p);d1=g[1]*c['ds']/(1-p*s)
    B=lambda y:c['lin'](d0,d1,y)
    assert B(u)==0 and g[3]==vt*B(t)
    Bprime=(d0-d1)/(1-s);assert Bprime!=0
    R=r/p;qr=[ev(q,R)for q in c['q']]
    dxr=[g[4]*v for v in qr];dxr[1]+=4*c['L'](R)*B(R);dxr[2]-=(1-r)*B(R)
    xstar=cross(c['dx'],dxr)
    assert any(xstar)
    f=sum_poly([[k*v for v in q]for k,q in zip(xstar,c['jj'])],lp)
    A=[J(mul(q,W0))for q in c['jj']]
    assert A[0]!=0
    assert all(A[i]*c['dx'][0]==A[0]*c['dx'][i]for i in (1,2))
    ct=ev(c['EF'],r)*A[0]/(g[4]*c['dx'][0]);assert ct!=0
    S2=nd([F(1),s]);T=lambda y:ev(S2,y)
    lU=T(tau)*(tau-t)/(T(u)*(u-t))
    Axi=-g[2]
    A1=-Bprime*(tau-u)*T(tau)*eta/T(t)-g[2]*lU
    assert A1!=0 and Axi!=0
    # Quotient of W(X) by X-v, for v a root; polynomial coefficient in v.
    six=[F(0)]*4
    for i in range(4):
        for k in range(4-i):
            six[k]+=W[i+k+1]*J(mul(f,K),i)
    return dict(c=c,r=r,W=W,piv=piv,g=g,ct=ct,A1=A1,Axi=Axi,Bprime=Bprime,
                six=six,f=f,xstar=xstar,qs=[A[i]for i in range(3)],dxr=dxr)

def generic_gcd(A,B,F):
    zero=F(0)
    def trim(A):
        while A and not A[-1]:A.pop()
        return A
    A,B=trim(A.copy()),trim(B.copy())
    while B:
        i=1/B[-1]
        while len(A)>=len(B):
            q=A[-1]*i;k=len(A)-len(B)
            for j,v in enumerate(B):A[k+j]-=q*v
            trim(A)
        A,B=B,A
    return [v/A[-1]for v in A]

def fval(xs,x):
    y=arb(0)
    for v in reversed(xs):y=y*x+QA(v)
    return y
def root_interval(f,lo,hi,n=360):
    from fractions import Fraction as F
    lo,hi=F(lo),F(hi)
    a,b=f(QA(lo)),f(QA(hi))
    assert (a<0 and b>0)or(a>0 and b<0),(a,b)
    sg=1 if a>0 else -1
    for _ in range(n):
        m=(lo+hi)/2;s=f(QA(m))
        assert 0 not in s,(lo,hi,s)
        if sg*s>0:lo=m
        else:hi=m
    mid=QA((lo+hi)/2);wd=QA((hi-lo)/2)
    return arb(mid,wd)

def exact_mesh():
    ctx.dps=190
    U,S=rational_eliminant()
    K=quotient(U);r=K(fmpq_poly([0,1]));m=mesh(K,r)
    assert generic_gcd(m['W'],m['six'],K)==[K(1)]
    rR=root_interval(lambda x:fval(list(U),x),".44783",".44784")
    def el(x):return fval(list(K(x).v),rR)
    allW=list(map(el,m['W']))
    _,_,_,eva,_,_,_=ar(QA)
    roots=[root_interval(lambda y:eva(allW,y),a,b,280)for a,b in [
        ('-.88371','-.88369'),('.59734','.59735'),('.80891','.80893'),('.95219','.95222')]]
    assert all(0 not in eva([i*v for i,v in enumerate(allW)][1:],x)for x in roots)
    assert all(0 not in x-y for x,y in combinations(roots,2))
    return m,rR,el,roots,U,S

if __name__=='__main__':
    m,r,el,roots,U,S=exact_mesh()
    print('true degree-three monic shared-r eliminant:',U)
    print('real root brackets of the exact cubic:',len(S.intervals()))
    print('fixed algebraic field gcd(W,sixth) = 1')
    fmt=lambda v:v.str(15,radius=False)
    print('r',fmt(r),'four real W roots',*(fmt(x)for x in roots))
    print('t local',m['c']['t'],'vt, eta',m['c']['vt'],m['c']['eta'])
    print('physical live taps/factors',*(fmt(el(m[i]))for i in ['ct','A1','Axi','Bprime']))
    print('next projective components',*(fmt(el(a))for a in m['xstar']))
    print('fixed sixth residual',*(fmt(ar(QA)[3](list(map(el,m['six'])),x))for x in roots))
