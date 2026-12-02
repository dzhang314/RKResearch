#!/usr/bin/env python3
from ast import For,Module,parse
from itertools import permutations
from math import prod
from pathlib import Path
from sys import argv
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
import gc
if not direct:gc.disable()
from hashlib import sha256
from os import environ,pathsep
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-late-bank-recovery'))
f=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
       sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
t=parse(f.read_text())
assert isinstance(t.body[-1],For)
O=ModuleType('nongrid_quots'); O.__file__=str(f)
exec(compile(Module(body=t.body[:-1],type_ignores=[]),str(f),'exec'),O.__dict__)
A,E,RR=O.A,O.E,O.RR

def field_cases(p,a,b):
    f=(E.div(10*a*b,3),E.div(-5*(a+b),3),1)
    if direct:
        assert RR.squarefree(f)==f
        RR.init(E,p,f)
        yield RR.B,RR.Poly,RR.B((0,1)),2
    else:
        from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
        RF=fmpz_mod_poly_ctx(p)
        u,fs=RF(list(f)).factor()
        assert int(u)==1 and sum(j*w.degree() for w,j in fs)==2 and all(j==1 for w,j in fs)
        for ff,_ in fs:
            K=fq_default_ctx(modulus=ff,var='z',check_prime=False,check_modulus=False)
            yield K,fq_default_poly_ctx(K),K.gen(),ff.degree()

def moment(K,ns,t,dt,L4=None,L5=None):
    right=[t*t/2]
    if len(ns)>1:right.append(t**3/3+dt)
    if len(ns)>2:right.append(t**4/4+dt*L4(t))
    if len(ns)>3:right.append(t**5/5+dt*L5(t))
    return A.row(K,ns,tuple(right))

def scaled_initial(K,R,a,b,mode):
    z=K(1)
    x=R([K(0),K(1)])
    assert 3-5*(a+b)+10*a*b==K(0)
    poly=lambda t:t*(10*t*t-12*t+3)/6
    d=lambda t:poly(t)*(K(1) if mode==0 else (a**3/6)/poly(a))
    ns=(z,a,b) if mode==0 else (a,z,b) if mode==1 else (a,b,z)
    j=mode
    ds=tuple(map(d,ns))
    assert ds[0]==ns[0]**3/6 and all(t!=K(0) for t in ds)
    if direct:assert all(t.inverse()*t==1 for t in ds)
    v0=moment(K,ns[:1],ns[0],ds[0])
    v1=moment(K,ns[:2],ns[1],ds[1])
    rows=(v0,v1)
    def scalar(k,rr):
        return tuple((sum(q*t**k for q,t in zip(T,ns))-u**(k+1)/(k+1))/d0
                     for T,u,d0 in zip(rr,ns,ds))
    L4=A.interp(ns[:2],scalar(3,rows),x)
    v2=moment(K,ns,ns[2],ds[2],L4)
    rows=rows+(v2,)
    def signed(k,rr):
        return tuple(sum(q*d0*tt**k for q,d0,tt in zip(T,ds,ns))/d1
                     for T,d1 in zip(rr,ds))
    H=A.interp(ns[:2],signed(0,rows[:2]),x)
    assert signed(0,rows)[2]==H(ns[2])
    L5=A.interp(ns,scalar(4,rows),x)
    K1=A.interp(ns,signed(1,rows),x)
    g=A.row(K,ns,(K(0),K(1),L4(z)))
    assert sum(v*d*(t-z) for v,d,t in zip(g,ds,ns))==(K1-H)(z)
    assert sum(v*t**4 for t,v in zip(ns,g))==L5(z)
    l6=list(scalar(5,rows))
    k2=list(u-v for u,v in zip(signed(2,rows),signed(1,rows)))
    l6[j]=sum(w*t**5 for t,w in zip(ns,g))
    k2[j]=sum(w*d*t*(t-z) for t,d,w in zip(ns,ds,g))
    return x,ns,ds,H,K1,L4,L5,l6,k2

def lag(K,ns,x):
    return tuple(prod((x-u)/(t-u) for u in ns if u!=t) for t in ns)

def third_lift(K,R,c,info):
    x,ns,ds,H,K1,L4,L5,l6,k2=info
    ts=ns+(c,)
    zr=K(1)
    v0=(c**2/2,c**3/3,c**4/4,c**5/5)
    v1=(K(0),K(1),L4(c),L5(c))
    T0,T1=(A.row(K,ts,r) for r in (v0,v1))
    tar=(K1-H)(c)
    q=(sum(T*D*(t-zr) for T,D,t in zip(T0,ds,ns)),
       sum(T*D*(t-zr) for T,D,t in zip(T1,ds,ns))+(c-zr)*T0[-1]-tar,
       (c-zr)*T1[-1])
    assert all(v!=K(0) for v in (q[0],q[2]))
    if direct:
        assert all(v.inverse()*v==1 for v in (q[0],q[2]))
    UQ=R([t/q[-1] for t in q])
    Q=O.zquot(K,R,UQ)
    u=Q((0,1)); u_inv=Q((-q[1]/q[0],-q[2]/q[0]))
    assert u*u_inv==1
    tps=tuple(Q(v)+Q(w)*u for v,w in zip(T0,T1))
    l6c=u_inv*(sum(v*Q(t**5) for v,t in zip(tps,ts))-Q(c**6/6))
    k2c=u_inv*(sum(v*Q(t*(t-zr)*d) for v,t,d in zip(tps,ns,ds))+tps[-1]*u*Q(c*(c-zr)))
    return (Q,ts,tuple(map(Q,ds))+(u,),tuple(map(Q,l6))+(l6c,),tuple(map(Q,k2))+(k2c,),q[0]*q[2])

def fourth(K,R,r,info,ctx):
    x,ns,_,H,K1,L4,L5,l6,k2=info
    Q,ts,v,lvs,kvs,_=ctx
    assert r not in ts
    rs=ts+(r,)
    l=tuple(map(Q,lag(K,ts,r)))
    L6r=sum(a*b for a,b in zip(l,lvs))
    K2r=sum(a*b for a,b in zip(l,kvs))
    t0=tuple(map(Q,A.row(K,rs,(r**2/2,r**3/3,r**4/4,r**5/5,r**6/6))))
    t1=tuple(Q(a)+Q(b)*L6r for a,b in zip(
             A.row(K,rs,(K(0),K(1),L4(r),L5(r),K(0))),
             A.row(K,rs,(K(0),)*4+(K(1),))))
    zz=K(1)
    proj=[]
    for k,tar in enumerate((Q((K1-H)(r)),K2r)):
        pts=tuple(Q(t**k*(t-zz))*d for t,d in zip(ts,v))
        q=r**k*(r-zz)
        if direct:
            def eval_row(U):
                taps=tuple(A+U*B for A,B in zip(t0,t1))
                return sum(d*a for d,a in zip(pts,taps))+Q(q)*U*taps[-1]-U*tar
            h,j,k=(eval_row(Q(v)) for v in (0,1,-1))
            inv2=Q(K(1)/K(2))
            proj.append((h,(j-k)*inv2,(j+k)*inv2-h))
        else:
            proj.append((sum(a*b for a,b in zip(pts,t0)),
                         sum(a*b for a,b in zip(pts,t1))+Q(q)*t0[-1]-tar,
                         Q(q)*t1[-1]))
    return O.qnorm(K,O.subdet(Q,O.expansion(Q,*proj,2,2)))

for p in (202751,202987):
    A.p=p; O.p=p
    labels=E.set_prime(p,direct)
    RR.init(E,p,(0,1))
    for mode in range(3):
        n=m=0
        prod0=lg=1
        for a0,b0 in permutations(labels,2):
            for K,R,zeta,d0 in field_cases(p,a0,b0):
                a,b=K(a0)/zeta,K(b0)/zeta
                S0=scaled_initial(K,R,a,b,mode)
                rest={k:K(k)/zeta for k in labels if k not in (a0,b0)}
                for l0,l in rest.items():
                    n+=d0
                    data=third_lift(K,R,l,S0)
                    lg=lg*A.norm(data[-1],d0)%p
                    for r0,r in rest.items():
                        if r0==l0:continue
                        m+=d0
                        q=fourth(K,R,r,S0,data)
                        assert q!=K(0)
                        prod0=prod0*A.norm(q,d0)%p
        assert (n,m)==(240,720) and lg and prod0
        print(p,mode,'third placements/guard norm',n,lg,'fourth placements/signed norm',m,prod0,flush=True)
