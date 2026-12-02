#!/usr/bin/env python3
"""Complete regular interposed comparison, independent quadratic norms versus multivariate resultants."""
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
def packet(suffix):
    n,h=next((n,h) for n,h in pins.items() if n.endswith(suffix))
    return next(r/n for r in roots if (r/n/'SHA256SUMS').is_file() and
                sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==h)
vec=loads((here/'coeffs.json').read_text())
vec['R']=loads((packet('-fourth-copy-interposed-exterior-mean')/'coeffs.json').read_text())['R']
vec['S']=loads((packet('-fourth-copy-interposed-basepoint-ratio')/'base-cubic.json').read_text())
def prep(p):
    return {name:[(tuple(map(int,m)),int(n)*pow(int(d),-1,p)%p) for m,n,d in ls]
            for name,ls in vec.items()}
def specialize(data,b,c,p):
    bp,cp=tuple(pow(b,i,p) for i in range(24)),tuple(pow(c,i,p) for i in range(24))
    rs={}
    for nm,lst in data.items():
        ans={}
        for (i,j,*key),v in lst:
            key=tuple(key)
            ans[key]=(ans.get(key,0)+v*bp[i]*cp[j])%p
        rs[nm]={k:v for k,v in ans.items() if v}
    return rs

def standard(rs,S,P):
    F,Q,B,R,T=(S.from_dict(rs[k]) for k in ('F','P','B','R','S'))
    assert (F.degrees()[1],Q.degrees()[1],B.degrees()[1],R.degrees()[2])==(2,2,7,2)
    RQ=F.resultant(Q,1); RB=F.resultant(B,1)
    assert RQ.degrees()[2]==14 and RB.degrees()[2]==18
    AQ=R.resultant(RQ,2); AB=R.resultant(RB,2)
    def univ(z):
        k=z.to_dict()
        assert all(j==l==0 for i,j,l in k)
        return P([int(k.get((i,0,0),0)) for i in range(z.degrees()[0]+1)])
    return univ(AQ),univ(AB),univ(T)

def matrix(d,h,j):
    # Once b,c are fixed, each U polynomial is in ascending powers.
    out=[[{} for _ in range(j+1)] for _ in range(h+1)]
    for (u,v,z),c in d.items():out[v][z][u]=c
    return tuple(tuple(tuple(p.get(i,0) for i in range(max(p)+1)) if p else ()
                       for p in r) for r in out)

def direct_norm(rs,E,p):
    # Padded resultant against a quadratic.  In each chosen U fixture
    # the quadratic leading coefficient is a unit; the other height is padded.
    F,P,B,R=(matrix(rs[k],v,z) for k,v,z in (('F',2,0),('P',2,7),('B',7,9),('R',0,2)))
    fs=tuple(t[0] for t in F); rr=R[0]
    def norms(f,g,h,polynomial):
        assert len(f)==3 and f[2]
        li=E.inv(f[2]); a,b=-f[1]*li%p,-f[0]*li%p
        c0,c1=1,0
        if polynomial:
            h0,h1=(),()
            for x in g:
                h0=E.add(h0,E.sc(x,c0));h1=E.add(h1,E.sc(x,c1))
                c0,c1=b*c1%p,(c0+a*c1)%p
            r=E.add(E.mul(h0,h0),E.add(E.sc(E.mul(h0,h1),a),E.sc(E.mul(h1,h1),-b)))
            return E.sc(r,pow(f[2],h,p))
        h0=h1=0
        for x in g:
            h0=(h0+x*c0)%p;h1=(h1+x*c1)%p
            c0,c1=b*c1%p,(c0+a*c1)%p
        return (h0*h0+a*h0*h1-b*h1*h1)*pow(f[2],h,p)%p
    nodes=[]; qa=[]; ba=[]
    for u in range(120):
        f,r=tuple(E.at(t,u) for t in fs),tuple(E.at(t,u) for t in rr)
        if f[2]==0 or r[2]==0:continue
        y,z=(tuple(E.trim(E.at(t,u) for t in row) for row in mat) for mat in (P,B))
        y,z=norms(f,y,2,True),norms(f,z,7,True)
        assert len(y)<=15 and len(z)<=19
        qa.append(norms(r,y,14,False));ba.append(norms(r,z,18,False))
        nodes.append(u)
        if len(nodes)==108:break
    assert len(nodes)==108
    def ip(v,n):
        w,h=(),(1,)
        for i in range(n):
            u=nodes[i]
            k=(v[i]-E.at(w,u))*E.inv(E.at(h,u))%p
            w=E.add(w,E.sc(h,k));h=E.mul(h,(-u%p,1))
        assert all(E.at(w,u)==v[i] for i,u in enumerate(nodes[n:],n))
        return w
    assert all(j==l==0 for i,j,l in rs['S'])
    q=rs['S']
    return ip(qa,59),ip(ba,107),tuple(q.get((i,0,0),0) for i in range(4))

for p in (202751,202987):
    ns=L.prime_nodes(p); data=prep(p); cnt=0; out=[1]*4
    if not direct:
        from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx
        SS=fmpz_mod_mpoly_ctx.get(("u","v","z"),p); P=fmpz_mod_poly_ctx(p)
    for a,b,c in permutations(ns,3):
        ba,ca=b*pow(a,-1,p)%p,c*pow(a,-1,p)%p
        cs=specialize(data,ba,ca,p)
        if direct:
            E=L.E; aq,ab,S=direct_norm(cs,E,p)
            assert len(aq)==59 and len(ab)==97 and len(S)==4 and S[-1]
            g=E.mul
            cut=g((0,0,0,0,1),g(g((ba*ba%p,-6%p),(ba*ba%p,-6%p)),g(S,S)))
            div,rem=L.RR.quotrem(aq,cut)
            assert not rem and len(div)==47 and L.RR.gcd(div,ab)==(1,)
            vals=(aq[-1],ab[-1],S[-1],div[-1])
        else:
            aq,ab,S=standard(cs,SS,P)
            assert aq.degree()==58 and ab.degree()==96 and S.degree()==3
            x=P.gen(); cut=x**4*(ba*ba-6*x)**2*S**2
            div,rem=divmod(aq,cut)
            assert rem.is_zero() and div.degree()==46 and div.gcd(ab)==P(1)
            vals=(int(aq[58]),int(ab[96]),int(S[3]),int(div[46]))
        out=[q*v%p for q,v in zip(out,vals)]
        cnt+=1
    assert cnt==120 and all(out)
    print(p,cnt,'complete regular proper triples; projection, cubic and quotient leading norms; exact reduced gcd 1:',*out,flush=True)

