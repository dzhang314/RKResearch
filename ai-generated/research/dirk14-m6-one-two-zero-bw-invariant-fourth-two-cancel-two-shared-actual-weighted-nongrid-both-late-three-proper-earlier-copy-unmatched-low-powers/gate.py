#!/usr/bin/env python3
"""Earlier signed copies on two unmatched fixed second-ratio cells."""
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
def roles(y,a,b,c,j):
    return ((y,a,b,c),(a,y,b,c),(a,b,y,c))[j]
def test(K,R,z,a,b,c,j,k):
    one,zero=K(1),K(0);x=R([zero,one])
    t=roles(z,a,b,c,j); P=t[0]; t=tuple(w/P for w in t); z=z/P
    P,Q,Cc,S=t; e=P**3/6
    linear=L.basis(K,t[:2],False)
    ip,at,card,taps=L.interp,L.at,L.basis,L.taps
    M3,M4=card(K,t[:3],True),card(K,t,True); K3=card(K,t[:3],False)
    if k==1:
        vv=Q*Q*Cc-Q*Q-Q*Cc-Q+Cc
        U=Q/6; V=(3*Cc**4-2*Q*Cc**3-2*Cc**3)/(6*vv)
        assert V!=Cc/6
    else:
        vv=Q*Cc-3*Q+Cc
        U=Q*Q/6; V=(Cc**4-2*Q*Cc*Cc)/(6*vv)
        assert V!=Cc*Cc/6
    assert U!=zero and V!=zero and vv!=zero
    T=(Q**3/6-U)/(P*(Q-P)); delta=Q/2-T*P/Q
    H=ip(linear,(P/2,delta+e*T/U))
    L4=ip(linear,(3*P/2,P+Q+Q**3*(Q-2*P)/(12*U)))
    Y=taps(M3,(Cc*Cc/2,Cc**3/3+V,Cc**4/4+V*at(L4,Cc)))
    ds=(e,U,V); rows=((P/2,zero,zero),(T,delta,zero),Y)
    assert sum(d*w for d,w in zip(ds,Y))==V*at(H,Cc)
    K1=ip(K3,tuple(sum(t*d*y for t,d,y in zip(t[:3],ds,r))/d
                     for r,d in zip(rows,ds)))
    L5=ip(K3,tuple((sum(t**4*v for t,v in zip(t[:3],r))-s**5/5)/d
                     for r,s,d in zip(rows,t[:3],ds)))
    def m(s):return taps(M4,(s*s/2,s**3/3,s**4/4,s**5/5))
    def g(s):return taps(M4,(zero,one,at(L4,s),at(L5,s)))
    m0=m(S); g0=g(S)
    A1=sum((r-S)*w*d for r,w,d in zip(t[:3],m0,ds))
    B1=sum((r-S)*w*d for r,w,d in zip(t[:3],g0,ds))-(at(K1,S)-S*at(H,S))
    W=-A1/B1; D=ds+(W,)
    assert sum(d*(u+W*v) for d,u,v in zip(D,m0,g0))==W*at(H,S)
    # A no-exterior through-p pure comparison.
    u0=sum(d*(r-z)*w for d,r,w in zip(D,t,m(z)))
    # An interposed first exterior, physically after all four and before p.
    q=x
    for r in t:q=q*(x-r)
    prim=R([zero]+[q[i]/(i+1) for i in range(6)])
    ps=tuple(r for r in t if r!=z); ds0=tuple(D[i] for i,r in enumerate(t) if r!=z)
    X0=R(list(ip(card(K,ps,False),tuple(-prim(r)/(d*(r-z)) for r,d in zip(ps,ds0)))))
    F=R(list(K1))-x*R(list(H))-sum(d*w*(R([r])-x) for d,w,r in zip(D,g(x),t))
    assert F.degree()<=3 and X0.degree()<=2
    rr=L.padded(K,X0,F,2,3)
    return vv,U,V,B1,W,u0,X0[2],rr

def cpol(p,a,b,c,j,k,n):
    if direct:
        if j==0: # P=z,Q=a,R=b,S=c
            if k==2:return (-2*b*b*c%p,(a*b+3*a*c)%p)
            return ((a*b+a*c-3*b*c)%p,(b+c)%p) if n==0 else (((a+3*b)%p,1) if n==1 else (a,1))
        if j==1:
            if k==2:return (-2*b*b*c%p,(a*b+3*a*c)%p)
            return ((a*b+a*c-3*b*c)%p,(b+c)%p) if n==0 else (((a+3*b)%p,1) if n==1 else (a,1))
        if k==2:return (3*a*b*c%p,a*b%p,-2*c%p)
        return (c*(a+b)%p,(a+b-3*c)%p) if n==0 else ((a+b)%p,3)
    P=L.fmpz_mod_poly_ctx(p); z=P.gen()
    u,v,w,s=(P(x) if isinstance(x,int) else x for x in roles(z,a,b,c,j))
    if k==2:return u*v*w+(3*u*v-2*w*w)*s
    if n==0:return w*(u+v)+s*(u+v-3*w)
    return u+v+3*w if n==1 else u+v

for p in (202751,202987):
    ns=L.prime_nodes(p)
    if direct:KK,RR=L.RR.B,L.RR.Poly
    for k in (1,2):
        for j in range(3):
            for n in (0,):
                out=[1]*8; count=0
                for a,b,c in permutations(ns,3):
                    q=cpol(p,a,b,c,j,k,n)
                    if direct:
                        if len(q)==2:
                            ff=((q[0]*L.E.inv(q[1])%p,1),)
                        else:ff=L.factors(p,q)
                    else:
                        m,parts=q.factor()
                        assert int(m) and sum(f.degree() for f,d in parts)==q.degree() and all(d==1 for f,d in parts)
                        ff=tuple(f for f,d in parts)
                    for f in ff:
                        K,R,y,norm,d=L.field(p,f)
                        assert y!=K(0) and y!=K(1) and all(y!=K(t) for t in ns)
                        xx=test(K,R,y,K(a),K(b),K(c),j,k)
                        assert all(v!=K(0) for v in xx),(p,j,k,n,a,b,c,xx)
                        out=[u*norm(v)%p for u,v in zip(out,xx)]
                        count+=d
                assert count==(240 if k==2 and j==2 else 120) and all(out)
                print(p,k,j,n,count,'complete unmatched fixed-ratio places; paid pivot, true ratios, and both later placement norms:',*out,flush=True)

