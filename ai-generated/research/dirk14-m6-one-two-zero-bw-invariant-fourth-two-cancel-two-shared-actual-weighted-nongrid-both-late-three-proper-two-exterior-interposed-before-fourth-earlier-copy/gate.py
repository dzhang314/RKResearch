#!/usr/bin/env python3
"""First exterior between third and fourth, with actual nongrid copy among first three."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import combinations,permutations,product
from math import prod
from sys import argv
from pathlib import Path
from os import environ,pathsep
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
import gc
if not direct:gc.disable()
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-three-proper-two-exterior-first-copy-fourth'))
f=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
       sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
q=parse(f.read_text(),filename=str(f))
assert isinstance(q.body[-1],For) and not any(isinstance(t,For) for t in q.body[:-1])
J4=ModuleType('prior_clock_ring');J4.__file__=str(f)
exec(compile(Module(body=q.body[:-1],type_ignores=q.type_ignores),str(f),'exec'),J4.__dict__)
J,C=J4.J,J4.C
if direct:E,RR=J4.E,J4.RR
else:from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx

def syl(f,g,a,b,zero):
    assert f.degree()<=a and g.degree()<=b
    return J.syl_rows(tuple(f[i] for i in range(a,-1,-1)),
                      tuple(g[i] for i in range(b,-1,-1)),zero)
def padded(K,f,g,m,n):
    a,b=f.degree(),g.degree()
    if not direct: return J.gaussdet(K,syl(f,g,m,n,K(0)))
    if a<0 or b<0 or (a<m and b<n):return K(0)
    if a<m:return ((-1)**(m*n))*padded(K,g,f,n,m)
    accum=f[m]**(n-b)
    while g.degree()>0:
        r=f.rem(g)
        if not r:return K(0)
        a,b,c=f.degree(),g.degree(),r.degree()
        accum=accum*((-1)**(a*b))*g[b]**(a-c)
        f,g=g,r
    return accum*g[0]**f.degree()
def detring(R,rows):
    n=len(rows); out=[R(1)]+[R(0)]*((1<<n)-1)
    for r in range(1,1<<n):
        cols=[i for i in range(n) if r>>i&1]
        pos=len(cols)-1
        out[r]=sum((-1)**(pos-j)*rows[pos][i]*out[r^(1<<i)] for j,i in enumerate(cols))
    return out[-1]
def basis(K,ts,anchored):
    one,zero=K(1),K(0)
    factors=[]
    for t in ts:
        coeff=[one]; den=t if anchored else one
        for s in ts:
            if s==t:continue
            coeff=[(coeff[i-1] if i else zero)-s*(coeff[i] if i<len(coeff) else zero) for i in range(len(coeff)+1)]
            den=den*(t-s)
        factors.append(tuple(v/den for v in coeff))
    if direct and anchored:
        n=len(ts)
        A=[[t**(i+1) for t in ts]+[K(int(j==i)) for j in range(n)] for i in range(n)]
        for i in range(n):
            v=one/A[i][i]
            A[i]=[x*v for x in A[i]]
            for j in range(n):
                if i==j:continue
                v=A[j][i]
                A[j]=[x-v*y for x,y in zip(A[j],A[i])]
        out=tuple(tuple(r[n:]) for r in A)
        assert out==tuple(factors)
        return out
    return tuple(factors)
def taps(M,rhs):
    return tuple(sum(x*y for x,y in zip(rhs,r)) for r in M)
def at(p,t):
    u=0
    for v in reversed(p):u=u*t+v
    return u
def interp(L,vs):
    return tuple(sum(q*v[i] for q,v in zip(vs,L)) for i in range(len(L)))

def hull(K,ts):
    z=K(0);q=[z,K(1)]
    for t in ts:q=[(q[i-1] if i else z)-t*(q[i] if i<len(q) else z) for i in range(len(q)+1)]
    return (z,)+tuple(v/(i+1) for i,v in enumerate(q))
def source_data(K,proper,mode):
    ts=list(proper);ts.insert(mode,K(1)); P,Q,R,S=ts
    abcs=tuple(ts[:3]); ts=tuple(ts)
    e=P**3/6
    I4=hull(K,abcs); I5=hull(K,ts)
    rR=tuple(-at(I4,t)/prod(t-a for a in abcs if a!=t) for t in abcs)
    rS=tuple(-at(I5,t)/((t-K(1))*prod(t-a for a in proper if a!=t)) for t in proper)
    assert rR[-1]!=K(0) and rS[-1]!=K(0)
    P0,Q0,R0,S0=ts
    M3=basis(K,abcs,True); M4=basis(K,ts,True)
    K3=basis(K,abcs,False); K2=basis(K,abcs[:2],False)
    MP=taps(M4,tuple(S**i/i for i in range(2,6)))
    iab=tuple(abcs.index(t) for t in proper[:2])
    C=(K(1)/(P*(Q-P)),P/Q,K(1)/6,K(1)/12)
    def sample(cast,X,u,very):
        P,Q,R,S=tuple(map(cast,ts))
        ts3=(P,Q,R); U=cast(u); iz=cast(K(1)/u);e0=cast(e)
        la,lb,lc=tuple(map(cast,rR))
        den=(X-R)*(U*la*(X-Q)+e0*lb*(X-P))
        num=-e0*U*lc*(X-P)*(X-Q)
        ds=(e0*den,U*den,num)
        tap=(cast(Q0**3/6)-U)*cast(C[0])
        de=cast(Q0/2)-tap*cast(C[1])
        lowL=(U*cast(3*P0/2),U*(P+Q)+cast(Q0**3*(Q0-2*P0)/12))
        lowH=(U*cast(P0/2),U*de+e0*tap)
        def mat(M,r):return tuple(sum(x*cast(y) for x,y in zip(r,m)) for m in M)
        def ev(M,v,x):
            return sum(a*at(tuple(map(cast,r)),x) for a,r in zip(v,M))
        Lr=ev(K2,lowL,R); Hr=ev(K2,lowH,R)
        Y=mat(M3,(U*den*cast(R0**2/2),U*(den*cast(R0**3/3)+num),U*den*cast(R0**4/4)+num*Lr))
        F=(sum(y*d for y,d in zip(Y,ds))-num*den*Hr)*iz
        K1=(U*num*den*cast(P0**2/2),num*den*(U*de*Q+tap*e0*P),
            sum(y*t*d for y,t,d in zip(Y,ts3,ds)))
        Gx=mat(M3,(cast(0),U*num,num*ev(K2,lowL,X)))
        G=(ev(K3,K1,X)-X*num*den*ev(K2,lowH,X)-
           sum(a*(t-X)*d for a,t,d in zip(Gx,ts3,ds)))*iz
        if not very:return F,G
        A,B=(ds[i] for i in iab)
        mu,nu,xi=tuple(map(cast,rS))
        a,b,c=tuple(map(cast,proper))
        wD=(X-c)*(B*mu*(X-b)+A*nu*(X-a))*den
        wN=-A*B*xi*(X-a)*(X-b)
        B5=(U*num*cast(9*P0**2/5),num*(tap*P**4+de*Q**4-cast(Q0**5/5)),
            sum(y*t**4 for y,t in zip(Y,ts3))-U*den*cast(R0**5/5))
        Gs=mat(M4,(cast(0),U*num,num*ev(K2,lowL,S),ev(K3,B5,S)))
        c0=U*num*sum(d*(t-X)*cast(m) for d,t,m in zip(ds,ts3,MP))
        c1=sum(d*(t-X)*g for d,t,g in zip(ds,ts3,Gs))+(S-X)*U*num*den*cast(MP[-1])-ev(K3,K1,S)+X*num*den*ev(K2,lowH,S)
        c2=(S-X)*Gs[-1]*den
        H=c0*wD**2+c1*wN*wD+c2*wN**2
        return F,H
    return ts,sample,rR[-1]*rS[-1]

def rem(f,g):
    return f.rem(g) if direct else f%g
def quo_rem(K,R,f,g):
    y=R(0)
    while f.degree()>=g.degree():
        d=f.degree()-g.degree()
        q=R([K(0)]*d+[f[f.degree()]/g[g.degree()]])
        f=f-q*g
        y=y+q
    return y,f
def quotient(K,R,Z):
    zero,One=K(0),K(1)
    class Q:
        __slots__=('v',)
        def __init__(x,n=0):
            if isinstance(n,type(x)):x.v=n.v
            elif isinstance(n,type(zero)):x.v=R([n])
            else:x.v=R([K(n)])
        @classmethod
        def raw(t,v):
            x=object.__new__(t);x.v=rem(v,Z);return x
        def __add__(a,b):return type(a).raw(a.v+type(a)(b).v)
        __radd__=__add__
        def __neg__(a):return type(a).raw(-a.v)
        def __sub__(a,b):return type(a).raw(a.v-type(a)(b).v)
        def __rsub__(a,b):return type(a).raw(type(a)(b).v-a.v)
        def __mul__(a,b):return type(a).raw(a.v*type(a)(b).v)
        __rmul__=__mul__
        def __pow__(a,n):
            ret=type(a)(1)
            for _ in range(n):ret=ret*a
            return ret
        def inverse(a):
            f,g=Z,a.v
            u,v=R(0),R(1)
            while g.degree()>=0:
                q,r=quo_rem(K,R,f,g)
                f,g,u,v=g,r,v,u-q*v
            assert f.degree()==0
            c=type(a).raw(u*R([One/f[0]]))
            assert (a*c).v==R(1)
            return c
    return Q

def recover(w,m,cs):
    return tuple(sum(v*cs(c[i]) for c,v in zip(m,w)) for i in range(len(m)))

def mult_gate(Q,fg,hg):
    iv=fg[-1].inverse()
    a,b,c=tuple(x*iv for x in fg[:3])
    def timesU(v):return (-a*v[2],v[0]-b*v[2],v[1]-c*v[2])
    v=(Q(0),Q(0),Q(0))
    for k in reversed(hg):
        w=timesU(v); v=(w[0]+k,w[1],w[2])
    X=tuple(zip(v,timesU(v),timesU(timesU(v))))
    val=sum((-1)**sum(q[i]>q[j] for i,j in combinations(range(3),2))*
            prod(X[i][q[i]] for i in range(3)) for q in permutations(range(3)))
    return fg[-1],val

for p in (202751,202987):
    if direct:
        nodes=E.set_prime(p,True); RR.init(E,p,(0,1))
    else:
        RP=fmpz_mod_poly_ctx(p)
        u,fs=RP(list(C.D)).factor()
        assert int(u)==429 and len(fs)==6
        nodes=tuple(sorted(int(-f[0]/f[1]) for f,m in fs))
    parts={q:J.get_parts(p,nodes,q) for q in combinations(nodes,3)}
    for mode in range(3):
        count=0; gl=[1]*4
        for a0,b0,c0 in permutations(nodes,3):
            for f in parts[tuple(sorted((a0,b0,c0)))]:
                if direct:
                    k=len(f)-1; RR.init(E,p,f)
                    K,R,z=RR.B,RR.Poly,RR.B((0,1))
                    def norm(r):return r.norm()%p
                else:
                    k=f.degree()
                    K=fq_default_ctx(modulus=f,var='z',check_prime=False,check_modulus=False)
                    R,z=fq_default_poly_ctx(K),K.gen()
                    def norm(r):return int(r**((p**k-1)//(p-1)))%p
                pr=tuple(K(t)/z for t in (a0,b0,c0))
                t,sample,guard=source_data(K,pr,mode)
                P,Q,R0,S=t; z0=K(0)
                def id_(u):return u if isinstance(u,type(z0)) else K(u)
                xs=tuple(K(i) for i in range(11) if K(i) not in t[:3])[:7]
                assert len(xs)==7
                Mu=basis(K,tuple(K(i) for i in range(1,5)),False)
                vv=[]
                for x in xs:
                    f,g=zip(*(sample(id_,x,K(i),False) for i in range(1,5)))
                    F=R(list(recover(f,Mu,id_)))
                    G=R([c/((x-P)*(x-Q)) for c in recover(g,Mu,id_)])
                    delta=prod(x-s for s in t[:3])
                    vv.append(padded(K,F,G,3,3)/delta**6)
                L=R(list(recover(vv,basis(K,xs,False),id_)))
                assert L.degree()==6
                lead=L[6]; M=L*R([1/lead])
                QQ=quotient(K,R,M); x=QQ.raw(R([z0,K(1)]))
                zz=tuple(K(i) for i in range(1,12))
                f,h=zip(*(sample(QQ,x,u,True) for u in zz))
                FF=recover(f[:4],Mu,QQ)
                HH=recover(h,basis(K,zz,False),QQ)
                lc,res=mult_gate(QQ,FF,HH)
                gate=padded(K,M,res.v,6,5)
                lcg=padded(K,M,lc.v,6,5)
                gs=(guard,lead,lcg,gate)
                assert all(w!=K(0) for w in gs)
                gl=[u*norm(v)%p for u,v in zip(gl,gs)]
                count+=k
        assert count==360 and all(gl)
        print(p,mode,count,'complete places; primitives, sextic leading, quotient pivot and signed determinant norms:',*gl,flush=True)

