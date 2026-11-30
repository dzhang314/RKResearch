#!/usr/bin/env python3
"""Guarded arbitrary head-clock replay at two fixed nonzero correction knots."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations,permutations
from os import environ,pathsep
from pathlib import Path

HERE=Path(__file__).resolve().parent
PACKET="dirk14-m5-offgrid-terminal-repeat-exclusion"
INPUT_SHA="be3e59367e8d91396a901eebb44381db0f0fa20ca26c23634454fe882d5ce5de"
ROOTS=[Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(pathsep)]
parent=next(r/PACKET for r in ROOTS if (r/PACKET/"SHA256SUMS").is_file()
            and sha256((r/PACKET/"SHA256SUMS").read_bytes()).hexdigest()==INPUT_SHA)
for row in (parent/"SHA256SUMS").read_text().splitlines():
    digest,path=row.split(maxsplit=1)
    p=Path(path.removeprefix("*"));assert p.name==str(p)
    assert sha256((parent/p).read_bytes()).hexdigest()==digest
spec=spec_from_file_location("fixed_pair_terminal",parent/"replay.py")
term=module_from_spec(spec)
spec.loader.exec_module(term)
b=term.base

def polynomial_response(f,T,ell,lam,p):
    h=lam(f)
    ret=[]
    for k in (0,1):
        z=b.smul([a[k] for a in ell],-h,p)
        for j in (4,5,6):
            z=b.add(z,b.smul([a[k] for a in T[j]],b.cf(f,j),p),p)
        ret.append(z)
    return ret

def quotient_det(F,G,H,m,p):
    D=b.add(b.mul(F[0],G[1],p),b.smul(b.mul(F[1],G[0],p),-1,p),p)
    assert len(D)<=m+1 and H[-1]==1
    rem=D[:]
    Q=[0]*max(0,len(D)-len(H)+1)
    while len(rem)>=len(H):
        j=len(rem)-len(H)
        Q[j]=rem[-1]
        rem=b.add(rem,[0]*j+b.smul(H,-Q[j],p),p)
    assert not rem and b.mul(Q,H,p)==D
    if b.nmod_poly is not None:
        q,r=divmod(b.nmod_poly(D,p),b.nmod_poly(H,p))
        assert not r and [int(x) for x in q]==Q
    return Q

def homogeneous(f,X,Y,e,p):
    assert len(f)<=e+1
    val=sum(z*pow(X,i,p)*pow(Y,e-i,p) for i,z in enumerate(f))%p
    if Y:
        assert val==pow(Y,e,p)*b.ev(f,X*b.inv(Y,p)%p,p)%p
    return val

def fixed_resultant_4_1(f,g,p):
    assert len(f)<=5 and len(g)==2
    M=[[b.cf(f,j) for j in range(4,-1,-1)]]
    M.extend([0]*j+g[::-1]+[0]*(3-j) for j in range(4))
    out=b.bareiss(M)%p
    if b.nmod_mat is not None:
        assert int(b.nmod_mat(M,p).det())==out
        if len(f)==5 and g[1]:
            assert int(b.nmod_poly(f,p).resultant(b.nmod_poly(g,p)))==out
    return out

def run(p):
    roots,_=b.fixed_roots(p)
    count=nc=nq1=first=second=0
    det3_total,det4_total,res_total,rank_total=1,1,1,1
    for nodes in permutations(roots):
        a=nodes[0]
        half=a*b.inv(2,p)%p
        g=[0,a*half,-(a+half),1]
        assert not b.primitive(g,a,p)
        rows=term.prefix_rows(nodes,p)
        H3=b.product(([-r,1] for r in nodes[:3]),p)
        H4=b.product(([-r,1] for r in nodes[:4]),p)
        P3=[0]+H3
        P4=[0]+H4
        for j,f in ((3,P3),(4,P4)):
            assert all(b.primitive(f,y,p) for y in nodes[:j])
        cache={}
        for i in range(4):
            for j in range(i+1):
                f=b.anchored_cardinal(nodes,i,j,p)
                cache[i,j]=f,b.primitive(f,nodes[i],p)
        for u,v in combinations((*nodes[1:],1),2):
            count+=1
            gu,gv=b.ev(g,u,p),b.ev(g,v,p)
            assert gu and gv
            def lam(f):
                return (gv*b.ev(f,u,p)-gu*b.ev(f,v,p))%p
            assert not lam(g)
            B,ell,T,rank=term.pencil(rows,lam,p)
            rank_total=rank_total*rank%p
            A3=polynomial_response(P3,T,ell,lam,p)
            C3=polynomial_response([0]+P3,T,ell,lam,p)
            K3=quotient_det(A3,C3,H3,3,p)
            assert len(K3)==1 and K3[0],(p,nodes,u,v)
            det3_total=det3_total*K3[0]%p
            A4=polynomial_response(P4,T,ell,lam,p)
            C4=polynomial_response([0]+P4,T,ell,lam,p)
            K4=quotient_det(A4,C4,H4,5,p)
            assert K4 and len(K4)<=2,(p,nodes,u,v)
            X,Y=-K4[0]%p,b.cf(K4,1)
            det4_total=det4_total*(Y or K4[0])%p
            nc+=int(not Y)
            # A real constant quotient needs no resultant. Even if only its
            # reduction is constant, use homogeneous arithmetic below.
            Af=[homogeneous(f,X,Y,2,p) for f in A4]
            Cf=[homogeneous(f,X,Y,3,p) for f in C4]
            Q4=term.cleared_difference(nodes,(0,1,2,3),B,ell,T,lam,p,cache)
            nq1+=int(len(Q4)!=5)
            e0=fixed_resultant_4_1(Q4,Af,p)
            e1=fixed_resultant_4_1(Q4,Cf,p)
            assert e0 or e1,(p,nodes,u,v)
            first+=int(bool(e0))
            second+=int(not e0)
            res_total=res_total*(e0 or e1)%p
    assert count==10800 and first+second==count
    assert rank_total==term.EXPECTED[p][0]
    print(f"{p}: {count} fixed pairs; nonzero cube-quotient product {det3_total}; "
          f"affine-quotient product {det4_total}; {nc} reduced constant quotients.",flush=True)
    print(f"  Homogeneous fixed-degree Sylvester product {res_total}; "
          f"first/fallback {first}/{second}; {nq1} reduced quartic degree drops.",flush=True)
    return det3_total,det4_total,res_total,nc,first,second,nq1

if __name__=="__main__":
    expected={202751:(157710,80555,104188,0,10800,0,0),
              202987:(136570,86074,42304,0,10800,0,0)}
    for p, want in expected.items():
        assert run(p)==want
    print("Independent integer Bareiss and finite polynomial arithmetic agree"
          + (" with FLINT." if b.nmod_poly is not None else "."))
