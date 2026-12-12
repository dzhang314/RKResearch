#!/usr/bin/env python3
"""Exact f12 fixed-role pair ranks only, all over the degree-twelve base."""

import ast
import json
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb, prod
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx, nmod_poly

P, BASE = 19,12
Q=P**BASE
FROB=(0,1,2,4,3,6,5)
ORBIT_COUNTS={1:12,2:204}
F12="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-ground-type-preflight"
TWO="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight"
PINS={
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-ground-type-preflight": "e5a29e158a693bc5b19a2839c488044b7a2c0ccf01fdcfcfeef24c512f2a17fe",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight": "b680a708842d4b69bc318cc3ee53c4a0b324ded71c5328eb453ec55418376beb",
}
F12_OUT="2e20cb0b05d4cfa13e992214f097e9ab1710bd93b26c2609fceba3bc58e6c216"
FORM_SOURCE="d7e02d696b8a17eb26338cc27cffc865956f9cf0615e15de053a0ed97ca61bc0"
SELECTED="215cd02fb87e4f156536d49eccc9356cdb3f6d515ec1f33e5a5f8a0deb94f147"
SEPTIC="45cfeb6341c1d69da962dfb244068dc81b1e5118bad6376bb8b81c6294b08a86"
XTOQ="3b75fb7f204823b5eaa5d4fffd541e5c121ed5a03d4049c3554feacc88864f36"
RAW="2422975602a367453dfcc8215a3c5505ecbc3ff20c6f531bec1e93d7dfef3d91"
JOINED="e6f346306c6e5caed8e122bcb60c5cf859fed4ccd825d84ec78075074a0d7749"
RAW_OTHER="0d6952956699c1c602d575d11b4cd11b43e0149d1af8f73a259dd524453478f4"
JOINED_OTHER="a0139ec78c3018a57ded8d1fac495331aa30be02d836a9b221a4aa63d98202c2"
PRIME_PART="1ca00bb5872f9c043767839d1f96d9af22fc1e8bfb14ba81b643e27006929962"
GROUND1=nmod_poly([1],P)
GT=nmod_poly([0,1],P)


def require(value,where,info=None):
    if not value:
        raise ValueError((where,info))


def sha(x):
    return sha256(x).hexdigest()


def js(x):
    return json.dumps(x,ensure_ascii=True,separators=(",",":"))


def hs(x):
    return sha(js(x).encode("ascii"))


def report(name,value):
    print(name+" "+js(value),flush=True)


def only(lines,name):
    x,=[s[len(name):] for s in lines if s.startswith(name)]
    return json.loads(x)


def ground(a,degree,digest=None):
    require(type(a) is list and len(a)==degree+1 and a[-1]==1 and
            all(type(z) is int and 0<=z<P for z in a),"ground monic array",degree)
    require(digest is None or hs(a)==digest,"ground coefficient SHA",degree)
    return nmod_poly(a,P)


def data():
    own=Path(__file__).resolve().parent
    rows=(own/"PINNED.tsv").read_text().splitlines()
    require(rows[0]=="packet\tmanifest_sha256" and len(rows)==len(PINS)+1,"pin header")
    require(dict(line.split("\t") for line in rows[1:])==PINS,"exact pin rows")
    roots=tuple(Path(s).resolve() for s in
                environ.get("RK_M5_INPUT_ROOTS",str(own.parent)).split(pathsep))
    paths={n:next(root/n for root in roots if (root/n/"SHA256SUMS").is_file()
                  and sha((root/n/"SHA256SUMS").read_bytes())==d) for n,d in PINS.items()}
    out=(paths[F12]/"expected.txt").read_bytes()
    require(sha(out)==F12_OUT and (paths[F12]/"expected.stderr").read_bytes()==b"",
            "f12 exact type receipt")
    lines=out.decode("ascii").splitlines()
    pol=[json.loads(s[11:]) for s in lines if s.startswith("polynomial ")]
    wanted=[(12,SELECTED),(2,"48fc76ed66a7a209a5cdee30b6219d8f8e260ee1f1deb6fdcacdfef1e94710c9"),
            (24,PRIME_PART),(666,RAW),(642,JOINED),(594,RAW_OTHER),(570,JOINED_OTHER)]
    require(len(pol)==7 and [(a["degree"],a["sha256"]) for a in pol]==wanted,"prior ledger")
    f,linear,prime,raw,joined,other,joined_other=[
        ground(a["coefficients"],deg,dig) for a,(deg,dig) in zip(pol,wanted)]
    require(prime==ground([7,1],1)**12*linear**6 and raw==joined*prime and
            other*f**6==raw and joined_other*f**6==joined and other==prime*joined_other,
            "raw and separately joined exact reconstruction")
    require(raw.gcd(f)==f and other.gcd(f)==GROUND1 and f.gcd(prime)==GROUND1,
            "selected factor disjoint from both untested complements")
    mass=only(lines,"mass reconciliation ")
    require(mass=={"raw_after_f11":666,"separately_proved_prime_field_mass":24,
                   "separate_zero_clock_mass":12,"separate_two_linear_mass":12,
                   "joined":642,"selected_mass":72,"other_raw_if_selected":594,
                   "other_joined_if_selected":570,"removed_in_this_preflight":0},
            "separate prior exclusion arithmetic")
    typ=only(lines,"ground septic type ")
    require(typ["relative_degrees"]==[1,1,1,2,2] and typ["gcd_degrees"]==[3,7,3,7,3,7,3]
            and typ["relative_frobenius_period"]==2 and typ["native_extension_contexts"]==0
            and typ["split_fields"]==0 and typ["monic_coefficients_sha256"]==SEPTIC
            and hs(typ["monic_coefficients"])==SEPTIC and typ["X_to_q_sha256"]==XTOQ
            and hs(typ["X_to_q_coefficients"])==XTOQ,"actual ground septic type")
    require(pow(GT,Q,f)==GT and f.gcd(pow(GT,P**6,f)-GT)==GROUND1 and
            f.gcd(pow(GT,P**4,f)-GT)==GROUND1,"parameter irreducibility certificate")
    path=paths[TWO]/"preflight.py"
    src=path.read_bytes()
    require(sha(src)==FORM_SOURCE,"pinned homogeneous pair source")
    names={"integrate","multiplied","homogeneous"}
    selected=[x for x in ast.parse(src).body if isinstance(x,ast.FunctionDef) and x.name in names]
    require(len(selected)==3 and {x.name for x in selected}==names,"pair formula ingress")
    scope={"P":P}
    exec(compile(ast.Module(body=selected,type_ignores=[]),str(path),"exec"),scope)
    return pol[0]["coefficients"],typ,scope["homogeneous"]


def basis(a,n):
    c=[int(x) for x in a.to_list()]
    require(len(c)<=n and all(0<=v<P for v in c),"field basis")
    return c+[0]*(n-len(c))


def evaluate(a,t,E):
    require(type(a) is list and len(a)<=BASE and all(type(v) is int and 0<=v<P for v in a),
            "base coefficient encoding")
    x=E(0)
    for v in reversed(a):
        x=x*t+E(v)
    return x


def coeff(q,n):
    return [basis(q[j],n) for j in range(q.degree()+1)]


def poly_from_rows(a,t,E,R):
    return R([evaluate(row,t,E) for row in a]) if a else R.zero()


def get_field(mod,n,var):
    require(n==BASE,"fixed-role-only field degree")
    ground(mod,n)
    B=fmpz_mod_poly_ctx(P)
    E=fq_default_ctx(modulus=B(mod),var=var,fq_type="FQ_NMOD")
    require(E.degree()==n and int(E.order())==P**n,"exact field",n)
    return E,fq_default_poly_ctx(E)


def exact(a,b):
    q,r=divmod(a,b)
    require(r.is_zero() and q*b==a,"exact polynomial division")
    return q



def legendre(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]


def jacobi(n):
    return [(a+b)//2 for a,b in zip(legendre(n)[1:]+[0],legendre(n+1)[1:])]


def base_split(f,typ):
    E,R=get_field(f,BASE,"t")
    t=E.gen()
    X=R.gen()
    W=poly_from_rows(typ["monic_coefficients"],t,E,R)
    j7,j6=R(jacobi(7)),R(jacobi(6))
    require(W==(j7+j6*t)*E(pow(6435,-1,P)) and W.degree()==7 and W.is_monic() and
            W[0]!=E(0) and W.gcd(W.derivative()).is_one(),"actual good septic")
    Xq=poly_from_rows(typ["X_to_q_coefficients"],t,E,R)
    require(X.pow_mod(Q,W)==Xq,"preflight q-power reproduced in base")
    L=W.gcd(Xq-X)
    H=exact(W,L)
    require(L.degree()==3 and H.degree()==4 and L.gcd(H).is_one(),"linear/quadratic support split")
    Lr=L.roots()
    lead,fac=H.factor()
    require(len(Lr)==3 and all(m==1 for _,m in Lr) and len(fac)==2 and lead==E(1)
            and all(m==1 and q.degree()==2 and q.is_monic() for q,m in fac),
            "pinned type factored only in actual base")
    ls=sorted([z for z,_ in Lr],key=lambda z:basis(z,BASE))
    qq=sorted([q for q,_ in fac],key=lambda q:coeff(q,BASE))
    require(prod((X-z for z in ls),start=R.one())==L and qq[0]*qq[1]==H and
            all(z!=E(0) and z**Q==z for z in ls),"literal fixed roots and complete quartic")
    for q in qq:
        x=X%q
        y=x.pow_mod(Q,q)
        require(q.gcd(y-x).is_one() and y.pow_mod(Q,q)==x,"independent quadratic irreducibility")
    report("base factors",{"linears":[basis(z,BASE) for z in ls],
                           "quadratics":[coeff(q,BASE) for q in qq],
                           "parameter_degree":BASE,"native_absolute_24_constructed":False})
    return E,R,ls,qq



def all_orbits():
    all_={(r,u,a,b) for r in range(7) for u in range(7) if r!=u
          for a,b in combinations((i for i in range(7) if i not in (r,u)),2)}
    require(len(all_)==420,"all labeled role slots")
    seen=set()
    orbits=[]
    for z in sorted(all_):
        if z in seen:
            continue
        r,u,a,b=(FROB[i] for i in z)
        mate=(r,u,*sorted((a,b)))
        require(mate in all_ and mate not in seen,"involutive orbit",z)
        orbit=sorted({z,mate})
        require(z==orbit[0],"canonical orbit",z)
        seen.update(orbit)
        orbits.append((z,orbit))
    require(seen==all_ and Counter(len(o) for _,o in orbits)==ORBIT_COUNTS and len(orbits)==216,
            "fixed and moving orbit coverage")
    fixed=[z for z,o in orbits if len(o)==1]
    require(fixed==[(r,u,a,a+1) for r in range(3) for u in range(3) if r!=u for a in (3,5)],
            "two ordered fixed nodes and one full swapped pair")
    return orbits,fixed


class DiagonalValue:
    def __init__(self,d):
        self.d=d

    def gen(self):
        return self.d


def interpolate(R,E,ys,k):
    require(len(ys)==8 and 0<=k<=6,"fixed interpolation sample budget",k)
    X=R.gen()
    out=R.zero()
    for i,v in enumerate(ys[:k+1]):
        basis_=prod((X-E(j) for j in range(k+1) if i!=j),start=R.one())
        unit=pow(prod(i-j for j in range(k+1) if i!=j),-1,P)
        out+=basis_*(v*E(unit))
    require(out.degree()<=k and all(out(E(i))==v for i,v in enumerate(ys)),
            "fixed interpolation validation",k)
    return out


def fixed_forms(form,R,E,clocks,quartics,role):
    i,j,m,n=role
    quad=quartics[(m-3)//2]
    require(n==m+1 and m in (3,5) and quad.degree()==2 and quad.is_monic(),
            "swapped pair polynomial",role)
    a=R.gen()
    b=-a-quad[1]
    u,r=R([clocks[j]]),R([clocks[i]])
    rows=[]
    for v in range(8):
        pols=form(DiagonalValue(R([E(v)])),(a,b,u),r)
        res=[p%quad for p in pols]
        require(all(x.degree()<=0 for x in res),"fixed pair invariant descent",(role,v))
        rows.append([x[0] if x.degree()==0 else E(0) for x in res])
    return tuple(interpolate(R,E,[r[i] for r in rows],d)
                 for i,d in enumerate((3,3,6)))


def coef(g,i,E):
    return g[i] if i<=g.degree() else E(0)


def syl(M,F,E):
    a=[coef(M,i,E) for i in range(3,-1,-1)]
    b=[coef(F,i,E) for i in range(3,-1,-1)]
    z=E(0)
    return [[z]*i+c+[z]*(2-i) for c in (a,b) for i in range(3)]


def rank_det(matrix,E):
    A=[list(row) for row in matrix]
    rank,det=0,E(1)
    for j in range(6):
        p=next((i for i in range(rank,6) if A[i][j]!=E(0)),None)
        if p is None:
            continue
        if p!=rank:
            A[rank],A[p]=A[p],A[rank]
            det=-det
        v=A[rank][j]
        det*=v
        for i in range(rank+1,6):
            if A[i][j]==E(0):
                continue
            f=A[i][j]/v
            for k in range(j+1,6):
                A[i][k]-=f*A[rank][k]
            A[i][j]=E(0)
        rank+=1
    return rank,det if rank==6 else E(0)


def pair_info(M,F,G,E,R,role):
    rank,det=rank_det(syl(M,F,E),E)
    whole=M.is_zero() and F.is_zero()
    finite=R.zero() if whole else M.gcd(F)
    pole=coef(M,3,E)==E(0) and coef(F,3,E)==E(0)
    if whole:
        require(rank==0 and pole,"two identically zero pair",role)
        ip=None
    else:
        ip=min(3-q.degree() for q in (M,F) if not q.is_zero())
        require(finite.is_monic() and pole==(ip>0) and rank==6-finite.degree()-ip,
                "finite and infinity degree versus projective corank",role)
    require((rank<6)==(det==E(0))==(whole or finite.degree()>0 or pole),
            "padded pair projective equivalence",role)
    ans=None
    if rank<6:
        if whole:
            radical,bad,unit=None,None,None
        else:
            a=exact(finite,finite.gcd(finite.derivative()))
            b=a.gcd(G)
            c=exact(a,b)
            require(a.is_monic() and b.is_monic() and c.is_monic()
                    and a.gcd(a.derivative()).is_one() and c.gcd(G).is_one(),
                    "all guard-zero roots retained",role)
            radical,bad,unit=[coeff(w,BASE) for w in (a,b,c)]
        ans={"representative":role,"length":1,"rank":rank,"corank":6-rank,
             "M_padded":[basis(coef(M,j,E),BASE) for j in range(4)],
             "F_padded":[basis(coef(F,j,E),BASE) for j in range(4)],
             "guard":coeff(G,BASE),"finite_gcd":coeff(finite,BASE),
             "infinity":pole,"infinity_multiplicity":ip,"all_projective":whole,
             "finite_radical":radical,"finite_guard_zero":bad,"finite_guard_unit":unit}
    return rank,ans


def main():
    require(len(argv)==1,"fixed-role-only entry point")
    f,typ,form=data()
    orbits,fixed=all_orbits()
    E,R,ls,qs=base_split(f,typ)
    hist=Counter()
    survivors=[]
    charge=0
    for role in fixed:
        M,F,G=fixed_forms(form,R,E,ls,qs,role)
        rank,record=pair_info(M,F,G,E,R,role)
        hist[rank]+=1
        if record is not None:
            survivors.append(record)
            charge+=record["corank"]
            report("fixed survivor",record)
            require(charge<=6,"fixed corank exceeds exact six-order budget",charge)
    require(sum(hist.values())==12 and charge<=6,"complete fixed proof ledger")
    paid=6-charge<2
    if paid:
        require(len(survivors)>=2,"budget cannot hide additional individual vanishing roles")
    report("fixed certification",{"orbit_coverage_sha256":hs(orbits),"fixed":12,"moving":204,"all_roles":420,
                                  "fixed_rank_histogram":[[d,n] for d,n in sorted(hist.items())],
                                  "fixed_vanishing_roles":len(survivors),"fixed_corank_charge":charge,
                                  "remaining_formal_order_budget_upper":6-charge,
                                  "moving_nonvanishing_by_budget":204 if paid else 0,
                                  "moving_open":0 if paid else 204,"moving_evaluated":0,
                                  "survivor_records_sha256":hs(survivors)})
    report("complements unchanged",{"selected_sha256":SELECTED,"selected_mass":72,
                                    "raw_degree":666,"raw_sha256":RAW,
                                    "joined_degree":642,"joined_sha256":JOINED,
                                    "raw_other_degree":594,"raw_other_sha256":RAW_OTHER,
                                    "joined_other_degree":570,"joined_other_sha256":JOINED_OTHER,
                                    "no_f12_exclusion":True})
    print("No degree-24 context, moving pair evaluation, jet, fifth, valuation, or lift.")


if __name__=="__main__":
    main()
