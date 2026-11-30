#!/usr/bin/env python3
"""Exact replay of fixed two-clock corrections with inverse-zero off-grid head."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations,permutations
from math import prod
from os import environ,pathsep
from pathlib import Path

HERE=Path(__file__).resolve().parent
PACKET="dirk14-m5-offgrid-singleton-correction-exclusion"
INPUT_SHA="c8bf781ca72edd1cb62d19e2c7932bab699d732c96c6b81343eab6d78b3b069f"
ROOTS=[Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(pathsep)]
base_folder=next(r/PACKET for r in ROOTS if (r/PACKET/"SHA256SUMS").is_file()
                 and sha256((r/PACKET/"SHA256SUMS").read_bytes()).hexdigest()==INPUT_SHA)
for row in (base_folder/"SHA256SUMS").read_text().splitlines():
    digest,path=row.split(maxsplit=1)
    p=Path(path.removeprefix("*"));assert p.name==str(p)
    assert sha256((base_folder/p).read_bytes()).hexdigest()==digest
spec=spec_from_file_location("fixed_singleton_replay",base_folder/"replay.py")
base=module_from_spec(spec)
spec.loader.exec_module(base)
ev, inv, cf, product = base.ev, base.inv, base.cf, base.product

EXPECTED={202751:(67765,132867,123619),202987:(158314,175612,121962)}

def prefix_rows(nodes,p):
    saved=[]
    for i,j in base.PIVOT_INDICES[1:]:
        y=nodes[i-1]
        f=[0]*j+product(([-r,1] for r in (0,*nodes[:i])),p)
        assert len(f)==i+j+2<=7 and all(ev(f,r,p)==0 for r in (0,*nodes[:i]))
        J=base.primitive(f,y,p)
        weights=[J if i==k else 0 for k in range(1,6)]
        grades=[cf(f,j)*pow(y,k,p) for j,k in base.T_POS]
        saved.append((y,f,weights,grades))
    assert len(saved)==14
    return saved

def pencil(rows,lam,p):
    matrix,b=[],[]
    for y,f,weights,grades in rows:
        h=lam(f)
        r=weights+[-h,-y*h]+grades
        assert len(r)==16
        matrix.append([x%p for x in r[1:-1]])
        b.append([(-r[0])%p,(-r[-1])%p])
    s,det=base.gauss_affine(matrix,b,p)
    return [[1,0]]+s[:4],s[4:6],{4:s[6:8],5:s[8:11],6:s[11:]+[[0,1]]},det

def discrepancy(f,y,T,ell,lam,p):
    h=lam(f)
    return [(sum(cf(f,j)*ev([r[k] for r in T[j]],y,p) for j in (4,5,6))
                 -h*ev([r[k] for r in ell],y,p))%p for k in (0,1)]

def cleared_difference(nodes,indices,B,ell,T,lam,p,cache):
    m=max(indices)+1
    r=[]
    for i in indices:
        y=nodes[i]
        n=[]
        for j in range(i+1):
            f,J=cache[i,j]
            z=base.add(base.smul(B[i],J,p),discrepancy(f,y,T,ell,lam,p),p)
            n=base.add(n,base.mul(z,product((B[k] for k in range(m) if k!=j),p),p),p)
        z=inv(prod(y-nodes[k] for k in indices if k!=i),p)
        r=base.add(r,base.smul(n,z,p),p)
    assert len(r)<=m+1
    return r

def run(p,want):
    roots,_=base.fixed_roots(p)
    matrix_total,head_total,final_total,prim_total=1,1,1,1
    count=0
    for nodes in permutations(roots):
        a=nodes[0]
        half=a*inv(2,p)%p
        g=[0,a*half,-(a+half),1]
        assert all(not ev(g,z,p) for z in (0,a,half))
        assert not base.primitive(g,a,p)
        rows=prefix_rows(nodes,p)
        f=product(([-r,1] for r in (0,*nodes[:4])),p)
        cache={}
        for i in range(5):
            for j in range(i+1):
                P=base.anchored_cardinal(nodes,i,j,p)
                cache[i,j]=P,base.primitive(P,nodes[i],p)
        for rho in nodes[:4]:
            J=base.primitive(f,rho,p)
            assert J
            prim_total=prim_total*J%p
        for u,v in combinations((*nodes[1:],1),2):
            count+=1
            gu,gv=ev(g,u,p),ev(g,v,p)
            assert gu and gv
            def lam(f):
                return (gv*ev(f,u,p)-gu*ev(f,v,p))%p
            assert not lam(g)
            B,ell,T,det=pencil(rows,lam,p)
            matrix_total=matrix_total*det%p
            for rho in (*nodes[4:],1,0):
                aa=discrepancy(f,rho,T,ell,lam,p)
                bb=discrepancy([0]+f,rho,T,ell,lam,p)
                d=(aa[0]*bb[1]-aa[1]*bb[0])%p
                assert d,(p,nodes,u,v,rho)
                assert base.bareiss([aa,bb])%p==d
                if base.nmod_mat is not None:
                    assert int(base.nmod_mat([aa,bb],p).det())==d
                head_total=head_total*d%p
            f4=cleared_difference(nodes,(0,1,2,3),B,ell,T,lam,p,cache)
            f5=cleared_difference(nodes,(0,1,2,4),B,ell,T,lam,p,cache)
            ret=base.leading_sylvester(f4,f5,4,5,p)
            assert ret,(p,nodes,u,v)
            final_total=final_total*ret%p
    assert count==10800 and (matrix_total,head_total,final_total)==want
    print(f"{p}: {count} stable 14x14 determinants product {matrix_total}; "
          f"2880 repeated-clean primitives product {prim_total}.",flush=True)
    print(f"  {4*count} affine head determinants product {head_total}; "
          f"{count} degree-(4,5) Sylvester determinants product {final_total}.",flush=True)

if __name__=="__main__":
    for p,want in EXPECTED.items():
        run(p,want)
    print("Exact integer Bareiss and finite modular arithmetic agree"
          + (" with independent FLINT." if base.nmod_mat is not None else "."))
