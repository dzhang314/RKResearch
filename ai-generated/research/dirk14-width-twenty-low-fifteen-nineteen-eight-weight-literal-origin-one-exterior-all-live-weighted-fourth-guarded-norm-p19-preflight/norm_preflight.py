#!/usr/bin/env python3
"""Unrun p19 norm-value crosscheck and separate synthetic transform test."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx

P=19
Q=P**3
N=Q-1
CAP=6780
BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
GROUP=BASE+"one-exterior-all-live-weighted-fourth-cubic-residue-p19-grouped-baseline"
COMPLETE=BASE+"one-exterior-all-live-weighted-fourth-cubic-residue-p19-complete"


def load_shared():
    own=Path(__file__).resolve().parent
    pins=dict(line.split("\t") for line in (own/"PINNED.tsv").read_text().splitlines()[1:])
    roots=tuple(Path(r).resolve() for r in
                environ.get("RK_M5_INPUT_ROOTS",str(own.parent)).split(pathsep))
    folder=next(r/GROUP for r in roots if (r/GROUP/"SHA256SUMS").is_file() and
                sha256((r/GROUP/"SHA256SUMS").read_bytes()).hexdigest()==pins[GROUP])
    end=next(r/COMPLETE for r in roots if (r/COMPLETE/"SHA256SUMS").is_file() and
                sha256((r/COMPLETE/"SHA256SUMS").read_bytes()).hexdigest()==pins[COMPLETE])
    assert sha256((end/"SLICES.tsv").read_bytes()).hexdigest()==(
        "0a22139bc26a77c0c9621941046efc0f2cf5f033f9bf185a1ba7cbf9d8af226e")
    names={n:h for h,n in (s.split(maxsplit=1) for s in
                          (folder/"SHA256SUMS").read_text().splitlines())}
    f=folder/"baseline.py"
    src=f.read_bytes()
    assert sha256(src).hexdigest()==names["baseline.py"]
    scope={"__name__":"checked_grouped","__file__":str(f)}
    exec(compile(src,str(f),"exec"),scope)
    return scope


def key(x):
    return tuple(int(i) for i in x.to_list())


def fixed_field():
    mod=fmpz_mod_poly_ctx(P)([2,0,0,1])
    assert mod.is_irreducible()
    return fq_default_ctx(modulus=mod,var="u",fq_type="FQ_NMOD")


def deterministic_sample_parameter(E,idx):
    a,b,c=idx
    R=fq_default_poly_ctx(E)
    f=R([c,b,a,1])
    roots=f.roots()
    assert len(roots)==3 and all(m==1 for s,m in roots)
    t=min((s for s,m in roots),key=key)
    conj=(t,t**P,t**(P*P))
    assert {key(s) for s in conj}=={key(s) for s,m in roots}
    assert t**P!=t and t**Q==t
    return t


def det3(cols):
    a,d,g=cols[0]
    b,e,h=cols[1]
    c,f,i=cols[2]
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def padded_direct(R,f,g,F):
    if f[3]==0 and g[3]==0:
        return F(0)
    if f[3]==0:
        return -padded_direct(R,g,f,F)
    l=f[3]
    assert l!=0
    q=f*(1/l)
    X=R.gen()
    cols=[g*X**j % q for j in range(3)]
    return l**3*det3([[c[i] for i in range(3)] for c in cols])


def pad(x,d):
    p=key(x)
    assert len(p)<=d
    return p+(0,)*(d-len(p))


def inverse_minor_once(F,img,d):
    emb=(F(1),img,img*img)
    cols=[pad(z,d) for z in emb]
    for ix in combinations(range(d),3):
        mat=tuple(tuple(c[i] for i in ix) for c in cols)
        a=det3(mat)%P
        if a:
            return emb,ix,mat,pow(a,-1,P)
    raise AssertionError("no rank-three coordinate minor for the pinned cubic embedding")


def restrict_value(E,z,d,recover):
    assert z**Q==z
    emb,ix,mat,di=recover
    cs=pad(z,d)
    rhs=tuple(cs[i] for i in ix)
    coords=[(det3([rhs if i==j else mat[i] for i in range(3)])*di)%P
            for j in range(3)]
    assert z==sum(v*a for v,a in zip(emb,coords))
    return E(coords)


def poly_coords(f):
    return tuple(key(f[i]) for i in range(f.degree()+1))


def checked_ratio(r,u,a,b,role,idx):
    factors=(r,u,r-u,r-a,r-b,u-a,u-b)
    assert all(x!=0 for x in factors),("zero guarded norm denominator",idx,role,
                                        tuple(key(x) for x in factors))
    den=r**10*(r-u)**4*(r-a)**2*(r-b)**2*(u-a)*(u-b)*u
    assert den!=0
    return den


def role_value(eng,F,R,M,F_u,guard,r,u,a,b,idx,role,direct):
    den=checked_ratio(r,u,a,b,role,idx)
    if direct:
        A,B,C,ms,fs,gs=eng["normalized"](R,(a,b,u),r)
        assert all(v!=0 for v in (ms,fs,gs))
        assert A==M*ms and B==F_u*fs and C==guard*gs
        raw=padded_direct(R,A,B,F)/(ms**3*fs**3)
        assert raw==eng["sylvester"](M,F_u,F),("padded resultant discrepancy",idx,role)
    else:
        raw=eng["sylvester"](M,F_u,F)
    assert raw!=0,("zero baseline resultant",idx,role,M.degree(),F_u.degree(),
                   poly_coords(M),poly_coords(F_u),poly_coords(guard))
    return raw/den


def values(direct):
    G=load_shared()
    _,eng,j7,j6,proof=G["load_inputs"]()
    assert len(proof)==16 and len(set(proof))==16
    E=fixed_field()
    fields={}; groups={}; recover={}
    rows=[]
    total_groups=total_roles=0
    for idx in proof:
        base_t=deterministic_sample_parameter(E,idx)
        F,R,nodes,frob,shape,m,t,img=G["split_hull"](E,base_t,j7,j6,fields)
        d=3*m
        if m not in recover:
            recover[m]=inverse_minor_once(F,img,d)
        orbits=G["group_orbits"](frob,groups)
        ans=F(1)
        covered=0
        census=Counter()
        for orbit in orbits:
            ir,T=orbit[0]
            earlier=tuple(nodes[k] for k in T)
            r=nodes[ir]
            M,A,guard,S=G["group_forms"](R,earlier,r)
            value=F(1)
            for pos,iu in enumerate(T):
                ia,ib=(x for x in T if x!=iu)
                val=role_value(eng,F,R,M,A[pos],guard*S[pos],r,nodes[iu],nodes[ia],
                               nodes[ib],idx,(ir,iu,ia,ib),direct)
                value*=val
                census[M.degree(),A[pos].degree()]+=len(orbit)
                covered+=len(orbit)
            v=value
            for _ in orbit:
                ans*=v
                v=v**Q
            assert v==value
        assert covered==420 and ans!=0
        base_N=restrict_value(E,ans,d,recover[m])
        assert base_N!=0
        row=(idx,key(base_t),key(base_N),shape,d,len(orbits),covered,tuple(sorted(census.items())))
        rows.append(row)
        total_groups+=len(orbits);total_roles+=covered
        print("sample",json.dumps(row,separators=(",",":")),flush=True)
    assert total_groups==396 and total_roles==6720
    print("16 old parameter norm values:",sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest())
    print("396 orbit-representative groups, 1188 explicit selected-third values, 6720 raw roles.")
    print("No interpolation of actual norm values or additional parameter tested.")


def primitive_axis(E):
    for c in product(range(P),repeat=3):
        if not any(c):
            continue
        w=E(list(c))
        if all(w**(N//l)!=1 for l in (2,3,127)):
            assert w**N==1
            return w
    raise AssertionError("no primitive field element")


def powers(x,n):
    v=[x**0]
    for i in range(1,n):
        v.append(v[-1]*x)
    return v


def triangular(i):
    return i*(i-1)//2


def inverse_bluestein(R,H,w):
    n=len(H); assert n==N
    wp=powers(w,n)
    A=R([H[k]*wp[triangular(k+1)%n] for k in range(n)])
    B=R([wp[(-triangular(d))%n] for d in range(1-n,n)])
    assert A.degree()<=n-1 and B.degree()==2*n-2
    C=A*B
    assert C.degree()<=3*n-3
    return [-(C[j+n-1]*wp[triangular(j)%n]) for j in range(n)]


def mixed_dft(v,w):
    n=len(v)
    pw=powers(w,n)
    if n==127:
        return [sum(v[k]*pw[(j*k)%n] for k in range(n)) for j in range(n)]
    r=2 if n%2==0 else 3
    assert n%r==0
    m=n//r
    branches=[mixed_dft(v[t::r],w**r) for t in range(r)]
    return [sum(pw[(s*t)%n]*branches[t][s%m] for t in range(r)) for s in range(n)]


def transform_test():
    E=fixed_field()
    R=fq_default_poly_ctx(E)
    X=R.gen()
    w=primitive_axis(E)
    wp=powers(w,N)
    assert len({key(x) for x in wp})==N and wp[-1]*w==1
    # A known sparse synthetic polynomial at the full proposed degree ceiling.
    base={0:5,3:4,17:1,384:3,4201:2,CAP:1}
    bank={}
    for e,c in base.items():
        bank[e+P]=(bank.get(e+P,0)+c)%P
        bank[e+1]=(bank.get(e+1,0)-c)%P
    deg=CAP+P
    poly=R([bank.get(j,0) for j in range(deg+1)])
    assert poly.degree()==6799 and poly[0]==0
    sample=[sum(wp[(k*e)%N]*c for e,c in bank.items()) for k in range(N)]
    inv=1/w
    b=inverse_bluestein(R,sample,inv)
    m=[-x for x in mixed_dft(sample,inv)]
    assert len(b)==len(m)==N and b==m
    assert all(x**P==x for x in b) and all(x==0 for x in b[deg+1:])
    assert R(b)==poly
    f,rem=divmod(R(b),X**P-X)
    assert rem.is_zero() and f.degree()==CAP
    expect=R([base.get(j,0) for j in range(CAP+1)])
    assert f==expect and f[0]==5
    checksum=sha256(json.dumps([key(x) for x in b],separators=(",",":")).encode()).hexdigest()
    print("synthetic 6858-point Bluestein and mixed-radix inverses match all coefficients")
    print("H degree 6799; exact division by T^19-T gives degree 6780 and constant 5")
    print("full inverse coordinate digest",checksum)
    print("No actual DIRK norm value used in transform mode.")


if __name__=="__main__":
    assert argv[1:] in (["values"],["direct"],["transform"])
    if argv[1:]==["transform"]:
        transform_test()
    else:
        values(argv[1:]==["direct"])
