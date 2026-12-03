#!/usr/bin/env python3
"""Actual fourth singular ratio with an earlier signed opening."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import permutations
from json import loads
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:]); here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-fourth-copy-no-prior-clock-locus'))
src=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
         sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
tree=parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(n,For) for n in tree.body[:-1])
L=ModuleType('fixed_exact_clock_library'); L.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),L.__dict__)
def ugcd(K,R,f,g):
    if not direct:return f.gcd(g)
    while g.degree()>=0:f,g=g,f.rem(g)
    return f*(K(1)/f[f.degree()])
def labels(a,b,z,j):
    return ((z,a,b),(a,z,b),(a,b,z))[j]
def pa(K,R,a,b,c,j,i):
    # The other member of the pi pair is the fixed proper clock a or b.
    t=(a,b)[i]; zero,one=K(0),K(1)
    den=5*c-10*t
    assert den!=zero
    z=(3*c*c-5*t*c)/den
    assert z!=zero and z!=one and z not in ns
    u=labels(a/c,b/c,z/c,j)
    pos=u.index(t/c);q=3-j-pos
    f,g,(A,B,C),ds=L.figures(K,R,*u,'abc'[q])
    if q==0:
        assert f[0]==g[0]==zero
        f,g=(R([h[i] for i in range(1,4)]) for h in (f,g))
    assert f.degree()==g.degree()==2
    h=L.padded(K,f,g,2,2)
    assert h!=zero
    return den,z,f[2],g[2],h
def cb(K,R,a,b,c,j):
    one,zero=K(1),K(0)
    A=-3*c*c+5*(a+b)*c-10*a*b
    assert A!=zero
    z=-c*(2*c*c-3*(a+b)*c+5*a*b)/A
    assert z!=zero and z!=one and z not in ns
    pqr=labels(a/c,b/c,z/c,j); z=z/c
    P,Q,Cc=pqr;ts=pqr+(one,)
    F,G,guard,D=L.figures(K,R,*pqr,'cubic')
    assert F.degree()==G.degree()==3
    gg=ugcd(K,R,F,G); assert gg.degree()==1
    U=-gg[0]/gg[1];V=D[2](U);e=D[0][0]
    assert U!=zero and V!=zero
    I2,I3=L.basis(K,pqr[:2],False),L.basis(K,pqr,False)
    M3,M4=L.basis(K,pqr,True),L.basis(K,ts,True)
    inter,at,taps=L.interp,L.at,L.taps
    T=(Q**3/6-U)/(P*(Q-P));de=Q/2-P*T/Q
    H=inter(I2,(P/2,de+e*T/U))
    L4=inter(I2,(3*P/2,P+Q+Q**3*(Q-2*P)/(12*U)))
    Y=taps(M3,(Cc**2/2,Cc**3/3+V,Cc**4/4+V*at(L4,Cc)))
    D3=(e,U,V); rr=((P/2,zero,zero),(T,de,zero),Y)
    L5=inter(I3,tuple((sum(t**4*w for t,w in zip(pqr,r))-s**5/5)/d
        for s,r,d in zip(pqr,rr,D3)))
    K1=inter(I3,tuple(sum(t*d0*w for t,d0,w in zip(pqr,D3,r))/d for r,d in zip(rr,D3)))
    def m(y):return taps(M4,(y*y/2,y**3/3,y**4/4,y**5/5))
    def g(y):return taps(M4,(zero,one,at(L4,y),at(L5,y)))
    mz=m(z);wt=(one-z)*mz[-1];wl=sum((t-z)*d*w for t,d,w in zip(pqr,D3,mz))
    assert wt!=zero
    Vfix=-wl/wt
    W=R([zero,one]); D4=tuple(R([w]) for w in D3)+(W,)
    true=sum(d*(R([w])+W*y) for d,w,y in zip(D4,m(one),g(one)))-W*at(H,one)
    v0=true(Vfix); assert v0!=zero
    q=W
    for t in ts:q=q*(W-t)
    I=R([zero]+[q[k]/(k+1) for k in range(6)])
    ps=tuple(t for t in ts if t!=z); ds=tuple(d for t,d in zip(ts,D4) if t!=z)
    h=L.basis(K,ps,False)
    qx=L.interp(h,tuple((-I(t)/(t-z))*prod(d for l,d in enumerate(ds) if l!=k)
                           for k,t in enumerate(ps)))
    gco=tuple(taps(M4,(zero,one if i==0 else zero,L4[i] if i<2 else zero,L5[i])) for i in range(3))
    hx=tuple(R([(K1[i] if i<3 else zero)-(H[i-1] if 1<=i<=2 else zero)])-
             sum(d*((gco[i][j]*t if i<3 else zero)-(gco[i-1][j] if i>=1 else zero))
                 for j,(t,d) in enumerate(zip(ts,D4))) for i in range(4))
    assert sum(qx)==R(0) and sum(hx)==R(0)
    qq=(qx[1]+qx[2],qx[2]); hh=(hx[1]+hx[2]+hx[3],hx[2]+hx[3],hx[3])
    H2=L.detring(R,L.J.syl_rows(tuple(reversed(qq)),tuple(reversed(hh)),R(0)))
    assert true.degree()<=2 and H2.degree()<=3
    w=L.padded(K,true,H2,2,3)
    assert w!=zero
    return A,F[3],G[3],U,V,wt,v0,true[2],w
for p in (202751,202987):
    ns=L.prime_nodes(p)
    if direct:
        K,R=L.RR.B,L.RR.Poly
        def norm(x):return x.norm()%p
    else:
        R=L.fmpz_mod_poly_ctx(p);K=lambda v:R([v])[0]
        def norm(x):return int(x)%p
    ns=tuple(map(K,ns))
    for j in range(3):
        out=[1]*9; sig=[[1]*5 for q in range(2)]; count=0
        for a,b,c in permutations(ns,3):
            for i in range(2):
                tests=pa(K,R,a,b,c,j,i)
                sig[i]=[s*norm(t)%p for s,t in zip(sig[i],tests)]
            val=cb(K,R,a,b,c,j)
            assert all(t!=K(0) for t in val),(p,j,a,b,c,val)
            out=[s*norm(t)%p for s,t in zip(out,val)]
            count+=1
        assert count==120 and all(out) and all(map(all,sig))
        print(p,j,count,'singular fourth places; two pure-pivot and both original fourth/exterior exclusion norms:',*(t for s in sig for t in s),*out,flush=True)

