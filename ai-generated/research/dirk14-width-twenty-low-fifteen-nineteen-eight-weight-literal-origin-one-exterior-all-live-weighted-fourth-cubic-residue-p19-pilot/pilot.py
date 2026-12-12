#!/usr/bin/env python3
"""Bounded p19 degree-three residue pilot; never a global parameter sieve."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import lcm
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx

P=19
QREL=P**3
B=fmpz_mod_poly_ctx(P)
BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin"
ENGINE=BASE+"-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight"


def load_engine():
    here=Path(__file__).resolve().parent
    pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots=tuple(Path(root).resolve() for root in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    folder=next(root/ENGINE for root in roots if (root/ENGINE/"SHA256SUMS").is_file()
                and sha256((root/ENGINE/"SHA256SUMS").read_bytes()).hexdigest()==pins[ENGINE])
    names={n:h for h,n in (s.split(maxsplit=1) for s in
                              (folder/"SHA256SUMS").read_text().splitlines())}
    path=folder/"preflight.py"
    src=path.read_bytes()
    assert sha256(src).hexdigest()==names["preflight.py"]
    ns={"__name__":"checked_cubic_pair","__file__":str(path)}
    exec(compile(src,str(path),"exec"),ns)
    return ns,ns["load_comparison"]()


def monic(f):
    assert not f.is_zero()
    return f*(1/f[f.degree()])


def monic_base(f):
    assert not f.is_zero()
    return f*pow(int(f[f.degree()]),-1,P)


def moddet(rows):
    a=[list(row) for row in rows]
    n=len(a)
    assert all(len(row)==n for row in a)
    ans=1
    for k in range(n):
        i=next((i for i in range(k,n) if a[i][k]%P),None)
        if i is None:
            return 0
        if i!=k:
            a[k],a[i]=a[i],a[k]
            ans=-ans
        e=a[k][k]%P
        ans=ans*e%P
        einv=pow(e,-1,P)
        for i in range(k+1,n):
            c=a[i][k]*einv%P
            if c:
                for j in range(k+1,n):
                    a[i][j]=(a[i][j]-c*a[k][j])%P
    return ans%P


def base_resultant(f,g):
    n,m=f.degree(),g.degree()
    u=[int(f[j]) for j in range(n,-1,-1)]
    v=[int(g[j]) for j in range(m,-1,-1)]
    return moddet([[0]*i+u+[0]*(m-1-i) for i in range(m)]
                 +[[0]*i+v+[0]*(n-1-i) for i in range(n)])


def critical(j7,j6,direct):
    G,H=B(j7),B(j6)
    x=B.gen()
    assert G.degree()==7 and H.degree()==6
    assert G.gcd(H).degree()==0 and G.gcd(G.derivative()).degree()==0
    assert H.gcd(H.derivative()).degree()==0
    C=monic_base(G.derivative()*H-G*H.derivative())
    assert C.degree()==12 and C.gcd(H).degree()==0

    def value(i):
        W=G+i*H
        if not direct:
            return base_resultant(W,W.derivative())
        cols=[W%C]
        for _ in range(11):
            cols.append((x*cols[-1])%C)
        return moddet([[int(cols[j][k]) for j in range(12)] for k in range(12)])

    f,van=B([0]),B([1])
    for i in range(13):
        d=(value(i)-int(f(i)))*pow(int(van(i)),-1,P)%P
        f=f+van*d
        van=van*(x-i)
    assert not f.is_zero() and f.degree()<=12 and int(f(13))==value(13)
    f=monic_base(f)
    # The two polynomials are proportional, including multiplicities.
    # Retain every factor, not just the eligible degree-three census.
    _,fac=f.factor()
    assert f==product_polys(B,[monic_base(g)**m for g,m in fac])
    fs=tuple(sorted((tuple(int(g[i]) for i in range(g.degree()+1)),m)
                    for g,m in fac))
    ident={ (coef[2],coef[1],coef[0]) for coef,m in fs if len(coef)==4}
    assert len(ident)<=4
    print("critical polynomial coefficients:",tuple(int(f[i]) for i in range(f.degree()+1)))
    print("critical factor coefficient tuples and multiplicities:",fs)
    print("critical cubic parameter identifiers:",tuple(sorted(ident)))
    return ident


def select_parameters(critical_ids):
    def no_root(a,b,c):
        return all((((i+a)*i+b)*i+c)%P for i in range(P))
    all_ids=tuple(q for q in product(range(P),range(P),range(1,P)) if no_root(*q))
    assert len(all_ids)==(P**3-P)//3==2280
    assert critical_ids.issubset(all_ids)
    fill=list(q for q in all_ids if q not in critical_ids)[:16-len(critical_ids)]
    selected=tuple(sorted(critical_ids.union(fill)))
    assert len(selected)==16
    print("selected cubic parameter identifiers (a,b,c):",selected)
    return selected


def key(v):
    return tuple(int(i) for i in v.to_list())


def product_polys(R,fs):
    out=R([1])
    for f in fs:
        out=out*f
    return out


def split_hull(param,j7,j6):
    a,b,c=param
    ident=[c,b,a,1]
    E=fq_default_ctx(modulus=B(ident),var="u",fq_type="FQ_NMOD")
    S=fq_default_poly_ctx(E)
    t0=E.gen()
    assert S(ident)(t0)==0
    W0=S(j7)+S(j6)*t0
    assert W0.degree()==7 and W0[0]!=0
    lc,factors=W0.factor()
    assert W0==product_polys(S,[S([lc]),*(g**k for g,k in factors)])
    shape=tuple(sorted((g.degree(),k) for g,k in factors))
    m=lcm(*(d for d,k in shape))
    assert 1<=m<=12
    F=fq_default_ctx(P,3*m,var="z",fq_type="FQ_NMOD")
    R=fq_default_poly_ctx(F)
    trs=R(ident).roots()
    assert len(trs)==3 and all(k==1 for v,k in trs)
    t=min((v for v,k in trs),key=key)
    assert {key(t),key(t**P),key(t**(P**2))}=={key(v) for v,k in trs}
    W=R(j7)+R(j6)*t
    X=R.gen()
    roots=tuple(sorted(W.roots(),key=lambda pair:key(pair[0])))
    assert sum(k for _,k in roots)==7 and all(v!=0 for v,_ in roots)
    assert W==W[7]*product_polys(R,[(X-v)**k for v,k in roots])
    tagged=tuple((v,j) for v,k in roots for j in range(k))
    where={(key(v),j):i for i,(v,j) in enumerate(tagged)}
    frob=tuple(where[key(v**QREL),j] for v,j in tagged)
    distinct={key(v):(v,k) for v,k in roots}
    once=set()
    cycles=[]
    for i,(v,k) in distinct.items():
        if i in once:
            continue
        seq=set()
        w=v
        while key(w) not in seq:
            j=key(w)
            seq.add(j)
            assert distinct[j][1]==k
            w=w**QREL
        assert key(w)==i and not once.intersection(seq)
        once.update(seq);cycles.append((len(seq),k))
    assert tuple(sorted(cycles))==shape and tuple(sorted(frob))==tuple(range(7))
    return F,R,W,tuple(v for v,j in tagged),frob,shape,m


def role_orbits(frob):
    roles={(i,j,k,l) for i in range(7) for j in range(7) if i!=j
           for k,l in combinations([h for h in range(7) if h not in (i,j)],2)}
    assert len(roles)==420
    while roles:
        t=min(roles)
        orbit=set()
        z=t
        while z not in orbit:
            assert z in roles
            orbit.add(z)
            a,b,c,d=(frob[k] for k in z)
            z=(a,b,min(c,d),max(c,d))
        assert z==t and len(orbit)<=12
        roles.difference_update(orbit)
        yield t,len(orbit)


def primitive(R,f):
    return R([0]+[f[i]*pow(i+1,-1,P) for i in range(f.degree()+1)])


def cleared_omegas(R,early,r,direct):
    # Coefficient pairs in D for W*omega_s, where W=prod(s)^3 Vandermonde^3.
    X=R.gen()
    pairs=[]
    for i,s in enumerate(early):
        v,w=(z for j,z in enumerate(early) if j!=i)
        wi=(-1)**i*v**3*w**3*(v-w)**3
        t1=(s-v)*(s-w)
        t2=2*((s-v)+(s-w))
        bb=2*t1+s*t2
        if direct:
            H=(X**2*(X-v)**2*(X-w)**2)*R([s*t1+bb*s,-bb])*wi
            pairs.append((H(r),-H.derivative()(r)))
        else:
            pr=(r-v)*(r-w)
            e=2*pr+2*r*((r-v)+(r-w))
            ll=(3*s-2*r)*t1-s*(r-s)*t2
            pairs.append((wi*r*pr*(ll*r*pr),wi*r*pr*(-ll*e+r*pr*bb)))
    return pairs


def companion_polynomial(R,Q,A,B_):
    X=R.gen()
    columns=[]
    for j in range(3):
        u,v=(A*X**j)%Q,(B_*X**j)%Q
        columns.append([R([u[i],v[i]]) for i in range(3)])
    a,d,g=columns[0]
    b,e,h=columns[1]
    c,f,i=columns[2]
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def standard_fifth(R,W,early,r,vpoly):
    X=R.gen()
    selected=product_polys(R,[X-r,*(X-s for s in early)])
    Q,rem=divmod(W*(1/W[7]),selected)
    assert rem.is_zero() and Q.degree()==3 and Q[3]==1
    divisor=X*selected
    vr=vpoly(r)
    omegas=cleared_omegas(R,early,r,False)
    ups=[]
    tes=[]
    for j in (0,1):
        A=primitive(R,X**j*divisor)
        B_=primitive(R,X**(j+1)*divisor)
        at_r=B_(r)-X*A(r)
        ups.append((B_-X*A)*vr-vpoly*at_r)
        ts=[R([0]),R([0])]
        for i,s in enumerate(early):
            up_s=(B_(s)-X*A(s))*vr-at_r*vpoly(s)
            pol=product_polys(R,[X-v for k,v in enumerate(early) if i!=k])*up_s
            for d in (0,1):
                ts[d]+=pol*omegas[i][d]
        tes.append(ts)
    pieces=[]
    for d in (0,1):
        L=ups[0]*tes[1][d]-ups[1]*tes[0][d]
        assert L.degree()<=11
        quo,rem=divmod(L,divisor)
        assert rem.is_zero() and quo.degree()<=6
        pieces.append(quo%Q)
    return companion_polynomial(R,Q,*pieces)


def direct_fifth(R,early,r,vpoly,omitted):
    # Expand locally around each omitted-index root using exact jets.
    X=R.gen()
    divisor=product_polys(R,[X,X-r,*(X-s for s in early)])
    omega=cleared_omegas(R,early,r,True)
    banks=[(primitive(R,X**j*divisor),primitive(R,X**(j+1)*divisor)) for j in (0,1)]
    factors=[]
    for e in omitted:
        k=int(e==0)+int(e==r)+sum(e==s for s in early)
        assert 0<=k<=4
        cut=X**(k+1)
        Y=X+e
        def jet(poly):
            out=R([0])
            for j in range(poly.degree(),-1,-1):
                out=(out*Y+poly[j])%cut
            return out
        den=jet(divisor)
        assert all(den[j]==0 for j in range(k)) and den[k]!=0
        ue=[]
        te=[]
        for A,B_ in banks:
            Ir=B_(r)-Y*A(r)
            ue.append(((jet(B_)-Y*jet(A))*vpoly(r)-jet(vpoly)*Ir)%cut)
            ts=[R([0]),R([0])]
            for i,s in enumerate(early):
                I_s=B_(s)-Y*A(s)
                V=(I_s*vpoly(r)-Ir*vpoly(s))
                for j,v in enumerate(early):
                    if j!=i:
                        V=(V*(Y-v))%cut
                for d in (0,1):
                    ts[d]=(ts[d]+V*omega[i][d])%cut
            te.append(ts)
        coeff=[]
        for d in (0,1):
            N=(ue[0]*te[1][d]-ue[1]*te[0][d])%cut
            assert all(N[j]==0 for j in range(k))
            coeff.append(N[k]/den[k])
        factors.append(R(coeff))
    assert len(factors)==3
    return product_polys(R,factors),factors


def factor_pairs(f):
    assert not f.is_zero()
    if f.degree()==0:
        return ()
    return tuple((monic(g),m) for g,m in f.factor()[1])


def factored_pair(R,M,F_):
    if M.is_zero() and F_.is_zero():
        return None
    if M.is_zero():
        return monic(F_)
    if F_.is_zero():
        return monic(M)
    a,b=factor_pairs(M),factor_pairs(F_)
    return product_polys(R,[g**min(m,next((n for h,n in b if h==g),0)) for g,m in a])


def direct_finite(R,g,K,factors):
    # None represents every finite D, not an empty or constant gcd.
    if g is None:
        return None if K.is_zero() else monic(K)
    if any(q.is_zero() for q in factors):
        return g
    out=R([1])
    for f,m in factor_pairs(g):
        if f.degree()==1:
            root=-f[0]
            n=sum(q.degree()==1 and q(root)==0 for q in factors)
            out*=f**min(m,n)
    return out


def infinity_order(fs):
    # A padded nonzero cubic has order 3-deg at [0:1].
    fixed=[3-f.degree() for f in fs if not f.is_zero()]
    return min(fixed) if fixed else None


def direct_infinity(M,F_,K,factors):
    base=[3-f.degree() for f in (M,F_) if not f.is_zero()]
    if all(not q.is_zero() for q in factors):
        assert not K.is_zero()
        base.append(sum(q.degree()==0 for q in factors))
    else:
        assert K.is_zero()
    return min(base) if base else None


def summary_one(R,W,nodes,t,j6,eng,direct):
    i,j,k,l=t
    r,u,a,b=[nodes[h] for h in t]
    early=(a,b,u)
    remaining=tuple(nodes[h] for h in range(7) if h not in t)
    assert len(remaining)==3
    M,F_,guard=eng["homogeneous"](R,early,r)
    clear_role=len({key(z) for z in (r,u,a,b)})==4
    if direct and clear_role:
        M2,F2,G2,ms,fs,gs=eng["normalized"](R,early,r)
        assert all(z!=0 for z in (ms,fs,gs))
        assert M2==M*ms and F2==F_*fs and G2==guard*gs
        M,F_,guard=M2,F2,G2
    X=R.gen()
    vpoly=X*R(j6)
    if direct:
        K,factors=direct_fifth(R,early,r,vpoly,remaining)
        g=factored_pair(R,M,F_)
        common=direct_finite(R,g,K,factors)
        oi=direct_infinity(M,F_,K,factors)
        # Compare both whole forms and exact gcds inside this same field.
        # Across processes a splitting field need not have the same coordinates.
        assert K==standard_fifth(R,W,early,r,vpoly)
        native_base=None if M.is_zero() and F_.is_zero() else monic(M.gcd(F_))
        assert g==native_base
        native_common=K if g is None else g.gcd(K)
        native_common=None if native_common.is_zero() else monic(native_common)
        assert common==native_common and oi==infinity_order((M,F_,K))
    else:
        K=standard_fifth(R,W,early,r,vpoly)
        g=None if M.is_zero() and F_.is_zero() else monic(M.gcd(F_))
        common=K if g is None else g.gcd(K)
        common=None if common.is_zero() else monic(common)
        oi=infinity_order((M,F_,K))
    assert max(M.degree(),F_.degree(),K.degree())<=3
    bg=tuple(sorted((f.degree(),m) for f,m in factor_pairs(g))) if g is not None else None
    cg=tuple(sorted((f.degree(),m) for f,m in factor_pairs(common))) if common is not None else None
    if common is not None and common.degree()>0 and not guard.is_zero():
        guard_only=(common//common.gcd(guard**3)).degree()==0
    else:
        guard_only=None
    status=(clear_role,M.degree(),F_.degree(),K.degree(),bg,cg,oi,guard_only,guard.is_zero())
    excluded=(cg==() and oi==0)
    return status,excluded


def run(direct):
    eng,cmp=load_engine()
    j7,j6=cmp["J7"],cmp["J6"]
    critical_ids=critical(j7,j6,direct)
    chosen=select_parameters(critical_ids)
    total=[0,0,0]
    for param in chosen:
        F,R,W,nodes,frob,shape,m=split_hull(param,j7,j6)
        assert any(k>1 for _,k in shape)==(param in critical_ids)
        stats,orbit_stats=Counter(),Counter()
        raw=reps=not_excluded=0
        for role,card in role_orbits(frob):
            status,excluded=summary_one(R,W,nodes,role,j6,eng,direct)
            raw+=card
            reps+=1
            not_excluded+=card*(not excluded)
            stats[status]+=card
            orbit_stats[(card,status)]+=1
        assert raw==420 and sum(stats.values())==420
        assert sum(orbit_stats.values())==reps
        print("parameter",param,"relative shape",shape,"split degree",3*m,
              "raw roles",raw,"role orbit reps",reps,"residual raw roles",not_excluded,flush=True)
        payload=repr(tuple(sorted(orbit_stats.items(),key=repr))).encode()
        print("role-orbit census digest",sha256(payload).hexdigest())
        print("census (distinct selected,deg M,F,K,baseline factors,joint factors,"
              "common infinity order,guard only,zero guard):")
        for row,n in sorted(stats.items(),key=lambda r:repr(r[0])):
            print(row,n)
        total[0]+=raw;total[1]+=reps;total[2]+=not_excluded
    assert total[0]==6720 and len(chosen)==16
    print("bounded pilot raw roles, role orbit reps, residual raw roles:",tuple(total))
    print("Whole cubic parameter stratum not tested; no broader exclusion is inferred.")


if __name__=="__main__":
    assert argv[1:] in ([],["direct"])
    run(bool(argv[1:]))
