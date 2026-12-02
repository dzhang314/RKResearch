#!/usr/bin/env python3
"""True first exterior before the last-originating nongrid copy."""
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

def data(K,R,a,b,c):
    one=K(1);zero=K(0);V=R([zero,one]);zz=R(0)
    e=a**3/6; ts=(a,b,c)
    M3=basis(K,ts,True); L3=basis(K,ts,False); L2=basis(K,ts[:2],False)
    def hull(ns):
        q=[zero,one]
        for t in ns:q=[(q[i-1] if i else zero)-t*(q[i] if i<len(q) else zero)
                       for i in range(len(q)+1)]
        m=tuple([zero]+[v/(i+1) for i,v in enumerate(q)])
        return tuple(at(m,t) for t in ts)
    f2=tuple(-t for t in hull(ts))
    f3=tuple(-v/(t-one) for t,v in zip(ts,hull(ts+(one,))))
    def lift(x):return R([x])
    def build(U):
        T=(b**3/6-U)/(a*(b-a)); delta=b/2-T*a/b
        L=interp(L2,(3*a*U/2,U*(a+b)+b**3*(b-2*a)/12))
        H=interp(L2,(a*U/2,U*delta+e*T))
        Y=taps(M3,(lift(U*c*c/2),V*U+U*c**3/3,V*at(L,c)+U*c**4/4))
        ds=(lift(e),lift(U),V)
        F=sum(v*w for v,w in zip(Y,ds))-V*at(H,c)
        K1=interp(L3,(V*(U*a*a/2),V*(U*delta*b+e*T*a),sum(y*v*t for y,v,t in zip(Y,ds,ts))))
        GX=tuple(taps(M3,(zz,V*U if i==0 else zz,V*L[i] if i<2 else zz)) for i in range(2))
        E=tuple(K1[i]-(V*H[i-1] if i else zz)-
                sum(d*((GX[i][j]*t if i<2 else zz)-(GX[i-1][j] if i else zz))
                       for j,(d,t) in enumerate(zip(ds,ts))) for i in range(3))
        mult=tuple(prod(w for i,w in enumerate(ds) if i!=j) for j in range(3))
        Q2,Q3=(interp(L3,tuple(m*v for m,v in zip(mult,vs))) for vs in (f2,f3))
        A=detring(R,J.syl_rows(tuple(reversed(Q2)),tuple(reversed(Q3)),zz))
        B=detring(R,J.syl_rows(tuple(reversed(Q2)),tuple(reversed(E)),zz))
        assert A.degree()<=3 and A[0]==A[1]==zero and B.degree()<=6
        return F,R([A[i]*(one/(U*U)) for i in (2,3)]),B
    return build

def form_interp(K,n):
    return basis(K,tuple(K(i) for i in range(1,n+1)),False)
def fit_res(R,card,vals):
    return R([sum(v*m[i] for v,m in zip(vals,card)) for i in range(len(card))])

for p in (202751,202987):
    if direct:
        nodes=E.set_prime(p,True); RR.init(E,p,(0,1))
    else:
        RP=fmpz_mod_poly_ctx(p)
        u,fs=RP(list(C.D)).factor()
        assert int(u)==429 and len(fs)==6 and all(m==f.degree()==1 for f,m in fs)
        nodes=tuple(sorted(int(-f[0]/f[1]) for f,m in fs))
    parts={q:J.get_parts(p,nodes,q) for q in combinations(nodes,3)}
    count=0; gl=[1]*2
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
            a,b,c=(K(t)/z for t in (a0,b0,c0))
            build=data(K,R,a,b,c)
            ar=form_interp(K,5);br=form_interp(K,25)
            vals=[[],[]]
            for i in range(1,26):
                F,A,B=build(K(i))
                if i<=5:vals[0].append(padded(K,F,A,2,1))
                vals[1].append(padded(K,F,B,2,6))
            H,G=(fit_res(R,q,t) for q,t in zip((ar,br),vals))
            assert H.degree()==4 and H[0]==K(0) and G.degree()<=24
            T=R([H[i] for i in range(1,5)])
            n=padded(K,T,G,3,24)
            gs=(T[3],n)
            assert all(t!=K(0) for t in gs)
            gl=[u*norm(v)%p for u,v in zip(gl,gs)]
            count+=k
    assert count==360 and all(gl)
    print(p,count,'complete cubic places; first reduced cubic and padded final resultant norms:',*gl,flush=True)

