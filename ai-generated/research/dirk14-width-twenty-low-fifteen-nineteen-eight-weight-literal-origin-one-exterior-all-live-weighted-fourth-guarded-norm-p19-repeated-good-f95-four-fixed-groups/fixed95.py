#!/usr/bin/env python3
"""f95 fixed groups only: common projective divisors across all three choices."""

import json
from hashlib import sha256
from math import comb,prod
from os import environ,pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,nmod_poly

P,N=19,95
BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-"
PREFIX="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-"
G95=PREFIX+"repeated-good-f95-ground-orbit-preflight"
TWO=BASE+"two-cubic-resultant-p19-preflight"
PINS={
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f95-ground-orbit-preflight": "34761453376104ebd5b22f80a47aba7da20d24f1d6a5fa0ecaa6bf12467144e1",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight": "b680a708842d4b69bc318cc3ee53c4a0b324ded71c5328eb453ec55418376beb",
}
G95_OUT="70e62c435ada8d61f39567b6a3bec6f507723d5068929c3b996aac5d9ef99c9c"
TWO_SOURCE="d7e02d696b8a17eb26338cc27cffc865956f9cf0615e15de053a0ed97ca61bc0"
RAW="0d6952956699c1c602d575d11b4cd11b43e0149d1af8f73a259dd524453478f4"
JOINED="a0139ec78c3018a57ded8d1fac495331aa30be02d836a9b221a4aa63d98202c2"


def need(x,name,info=None):
    if not x:
        raise ValueError((name,info))


def sha(x):
    return sha256(x).hexdigest()


def js(x):
    return json.dumps(x,ensure_ascii=True,separators=(",",":"))


def hs(x):
    return sha(js(x).encode("ascii"))


def report(name,data):
    print(name+" "+js(data),flush=True)


def only(lines,label):
    s,=[x[len(label):] for x in lines if x.startswith(label)]
    return json.loads(s)


def legendre(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]


def jacobi(n):
    return [(a+b)//2 for a,b in zip(legendre(n)[1:]+[0],legendre(n+1)[1:])]


def read_inputs():
    here=Path(__file__).resolve().parent
    rows=(here/"PINNED.tsv").read_text().splitlines()
    need(rows[0]=="packet\tmanifest_sha256" and len(rows)==len(PINS)+1,"pin header")
    need(dict(x.split("\t") for x in rows[1:])==PINS,"pin values")
    roots=tuple(Path(s).resolve() for s in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    ds={n:next(a/n for a in roots if (a/n/"SHA256SUMS").is_file() and
                sha((a/n/"SHA256SUMS").read_bytes())==d) for n,d in PINS.items()}
    raw=(ds[G95]/"expected.txt").read_bytes()
    need(sha(raw)==G95_OUT and (ds[G95]/"expected.stderr").read_bytes()==b"","exact type input")
    need(sha((ds[TWO]/"preflight.py").read_bytes())==TWO_SOURCE,"exact marked/first-adjoint source")
    lines=raw.decode("ascii").splitlines()
    item=only(lines,"selected f95 ")
    typ=only(lines,"ground septic type ")
    census=only(lines,"formal orbit census ")
    carry=only(lines,"unchanged residue complements ")
    need(item["degree"]==N and item["multiplicity"]==6,"selected degree and exponent")
    f=item["coefficients"]
    need(type(f) is list and len(f)==N+1 and f[-1]==1 and
         all(type(x) is int and 0<=x<P for x in f) and hs(f)==item["coefficients_sha256"],
         "exact selected coefficient array")
    need(typ["relative_degrees"]==[1,1,2,3] and typ["relative_period"]==6 and
         typ["native_extension_contexts"]==0 and typ["split_fields"]==0 and
         hs(typ["septic"])==typ["septic_sha256"] and hs(typ["X_to_q"])==typ["X_to_q_sha256"],
         "verified only the ground septic type")
    need(census["base_fixed_groups"]==4 and census["group_orbits"]==34 and
         census["role_orbits"]==88 and census["individual_roles"]==420 and
         census["role_period_counts"]==[[1,2],[2,5],[3,26],[6,55]] and
         census["actual_role_formula_evaluations"]==0,"actual group and role periods")
    need(carry=={"raw_degree":594,"raw_sha256":RAW,"joined_degree":570,"joined_sha256":JOINED,
                 "separately_excluded_prime_field_mass":24,"removed_in_this_preflight":0},
         "preserved raw and joined residue ledgers")
    f6=nmod_poly(f,P)**6
    need(f6.degree()==570 and hs([int(f6[i]) for i in range(571)])==JOINED,
         "exact carried sixth power")
    return f,typ,item["coefficients_sha256"],carry


def elem(row,t,E):
    need(type(row) is list and len(row)<=N and all(type(x) is int and 0<=x<P for x in row),
         "ground-basis coefficient")
    a=E(0)
    for c in reversed(row):
        a=a*t+E(c)
    return a


def basis(x):
    a=[int(i) for i in x.to_list()]
    need(len(a)<=N and all(0<=v<P for v in a),"base coefficient encoding")
    return a+[0]*(N-len(a))


def co(f):
    return [basis(f[i]) for i in range(f.degree()+1)]


def coef(f,i,E):
    return f[i] if i<=f.degree() else E(0)


def exact(a,b):
    q,r=divmod(a,b)
    need(r.is_zero() and a==q*b,"monic factor division")
    return q


def setup(f,typ):
    base=fmpz_mod_poly_ctx(P)
    E=fq_default_ctx(modulus=base(f),var="t",fq_type="FQ_NMOD")
    R=fq_default_poly_ctx(E)
    need(E.degree()==N and int(E.order())==P**N,"base field only")
    t=E.gen()
    X=R.gen()
    W=R([elem(row,t,E) for row in typ["septic"]])
    A=R([elem(row,t,E) for row in typ["X_to_q"]])
    need(W==(R(jacobi(7))+R(jacobi(6))*t)*E(pow(6435,-1,P))
         and W.degree()==7 and W.is_monic() and W[0]!=E(0) and W.gcd(W.derivative()).is_one(),
         "actual nonzero simple septic, exact generator")
    B=A.compose_mod(A,W)
    C=B.compose_mod(A,W)
    L=W.gcd(A-X)
    quad=exact(W.gcd(B-X),L)
    cubic=exact(W,L*quad)
    need(L.degree()==2 and quad.degree()==2 and cubic.degree()==3 and
         all(q.is_monic() and q[0]!=E(0) for q in (L,quad,cubic)) and
         L.gcd(quad*cubic).is_one() and quad.gcd(cubic).is_one() and
         quad.gcd(A-X).is_one() and (B-X)%quad==R.zero() and
         cubic.gcd(A-X).is_one() and (C-X)%cubic==R.zero(),
         "exact fixed linear factor, irreducible quadratic and irreducible cubic")
    disc=L[1]**2-4*L[0]
    need(disc!=E(0) and disc.is_square(),"two fixed roots")
    s=disc.sqrt()
    roots=sorted([(-L[1]+s)/E(2),(-L[1]-s)/E(2)],key=basis)
    need(roots[0]!=roots[1] and L==(X-roots[0])*(X-roots[1]) and
         all(r!=E(0) and A(r)==r and W(r)==E(0) for r in roots) and
         (C.compose_mod(C,W)-X).is_zero(),"fixed root and complete period")
    report("base factor data",{"fixed_roots":[basis(r) for r in roots],"quadratic":co(quad),
        "cubic":co(cubic),"absolute_degree":N,"relative_extension_contexts":0})
    return E,R,roots,quad,cubic


def tr(e,tau,E):
    v=e%tau
    return 3*coef(v,0,E)-tau[2]*coef(v,1,E)+(tau[2]**2-2*tau[1])*coef(v,2,E)


def det3(A):
    a,b,c=A[0]
    d,e,f=A[1]
    g,h,i=A[2]
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def norm_line(R,E,tau,v,w):
    X=R.gen()
    columns=[]
    for j in range(3):
        a,b=(v*X**j)%tau,(w*X**j)%tau
        columns.append([R([coef(a,i,E),coef(b,i,E)]) for i in range(3)])
    return det3(list(zip(*columns)))


def integral01(f,E):
    need(f.degree()<=9,"fixed unit denominators for moment integration")
    return sum((f[i]*E(pow(i+1,-1,P)) for i in range(f.degree()+1)),E(0))


def interpolate(R,E,values,degree):
    X=R.gen()
    result=R.zero()
    for i,k in enumerate(values[:degree+1]):
        u=E(pow(prod(i-j for j in range(degree+1) if j!=i),-1,P))
        b=prod((X-E(j) for j in range(degree+1) if j!=i),start=R.one())
        result+=b*(k*u)
    need(result.degree()<=degree and all(result(E(i))==k for i,k in enumerate(values)),
         "independent sample interpolation certificate",degree)
    return result


def group_forms(R,E,r,tau):
    X=R.gen()
    s=X%tau
    a=(s+tau[2])%tau
    b=(s*a+tau[1])%tau
    need((s*b+tau[0])%tau==R.zero(),"synthetic early quadratic coefficients")
    tp=tau.derivative()%tau
    ts=tau.derivative().derivative()%tau
    pr=(r*r+a*r+b)%tau
    rp=pr*r
    Eh=(pr*2+(s+(2*r+tau[2]))*(2*r))%tau
    L=((s*3-2*r)*tp-s*(-s+r)*ts)%tau
    B=(tp*2+s*ts)%tau
    rx=X*r
    hv=tau.compose(rx)
    v=[integral01(X**(j+1)*hv,E) for j in range(3)]
    need(v==[sum((tau[k]*r**k*E(pow(j+k+2,-1,P)) for k in range(4)),E(0))
             for j in range(3)],"moment source comparison")
    A0,A1,A2=v
    ell0,ell1=A2-A1,A0-A1
    Lhat=(R([r*ell0])+s*ell1)%tau
    gamma=A0*A2-A1*A1
    tau_r=tau(r)
    need(tau_r!=E(0) and r!=E(0) and tau[0]!=E(0) and tau.gcd(tau.derivative()).is_one(),
         "good fixed-group clock divisors")
    cup=X*(X-E(1))*R([ell0,ell1])
    J=[integral01(cup*X**j,E) for j in range(3)]
    Shat=(b*J[0]+a*(r*J[1])+r*r*J[2])%tau

    samples=[]
    for j in range(8):
        D=E(j)
        z=rp-Eh*D
        S=(z*(-s+r)-rp*D)%tau
        V=(z*L+rp*B*D)%tau
        direction=(s*S)%tau
        n=norm_line(R,E,tau,V,direction)
        need(n.degree()<=3,"rank-three norm degree")
        trv=tr(V,tau,E)
        adj=(V*V-V*trv+E(pow(2,-1,P))*(trv*trv-tr(V*V,tau,E)))%tau
        marked=coef(n,1,E)
        need(marked==tr(direction*adj,tau,E),"norm coefficient versus adjugate trace")
        delta=r*gamma-D*tau_r*(ell0+ell1)
        F=(S*(s+(D-r))*(r*delta)+S*Lhat*(D*D*tau_r)+s*tp*Shat*(D*D*r**3))%tau
        G=(S*(D*delta*coef(n,0,E)))%tau
        samples.append((marked,[coef(F,k,E) for k in range(3)],[coef(G,k,E) for k in range(3)]))
    M=interpolate(R,E,[v[0] for v in samples],3)
    fs=[interpolate(R,E,[v[1][j] for v in samples],3) for j in range(3)]
    gs=[interpolate(R,E,[v[2][j] for v in samples],6) for j in range(3)]
    return M,fs,gs


def guard_norm_mod(R,E,tau,gs,h):
    X=R.gen()
    columns=[]
    for j in range(3):
        v=[R.zero() for _ in range(3)]
        for i,g in enumerate(gs):
            drop=(X**(i+j))%tau
            for k in range(3):
                v[k]=(v[k]+g*coef(drop,k,E))%h
        columns.append(v)
    return det3(list(zip(*columns)))%h


def analyse(R,E,r,tau,M,fs,gs):
    need(not M.is_zero(),"identically zero group M would cost nine formal orders")
    g=M.monic()
    for f in fs:
        g=g.gcd(f)
    ip=min(3-f.degree() for f in [M,*fs] if not f.is_zero())
    d=g.degree()+ip
    need(g.is_monic() and 0<=ip<=3 and 0<=d<=3,"homogeneous universal gcd")
    rad=exact(g,g.gcd(g.derivative()))
    norm=guard_norm_mod(R,E,tau,gs,rad) if rad.degree()>0 else R.zero()
    possible=rad.gcd(norm)
    definite=exact(rad,possible)
    need(rad.is_monic() and rad.gcd(rad.derivative()).is_one() and possible.is_monic()
         and definite.is_monic() and definite.gcd(norm).is_one(),"guard norm split")
    return {"r":basis(r),"early_cubic":co(tau),"M":co(M),"F_coeffs":[co(f) for f in fs],
            "guard_coeffs":[co(t) for t in gs],"common_finite_gcd":co(g),
            "common_infinity_multiplicity":ip,"common_projective_degree":d,
            "finite_radical":co(rad),"guard_norm_mod_radical":co(norm),
            "possible_guard_zero_in_some_slot":co(possible),
            "definite_guard_unit_in_all_slots":co(definite),
            "formal_order_lower_charge":3*d}


def main():
    need(len(argv)==1,"only the four fixed-group choices")
    f,typ,fhash,carry=read_inputs()
    E,R,roots,quad,cubic=setup(f,typ)
    X=R.gen()
    # Whole cubic groups first: the verified f11 shared-root mechanism.
    groups=[(i,"cubic",cubic) for i in range(2)]+[
           (i,"linear_plus_quadratic",(X-roots[1-i])*quad) for i in range(2)]
    need(len({(i,js(co(g))) for i,_,g in groups})==4,"four distinct fixed groups")
    report("candidate fixed groups",[[i,k,co(g)] for i,k,g in groups])
    seen=0
    paid=0
    hit=[]
    for i,kind,group in groups:
        M,fs,gs=group_forms(R,E,roots[i],group)
        rec=analyse(R,E,roots[i],group,M,fs,gs)
        seen+=1
        paid+=rec["formal_order_lower_charge"]
        report("group result",{"r_index":i,"kind":kind,**rec})
        need(paid<=6,"formal group charge exceeds exact six-order budget",paid)
        if rec["common_projective_degree"]:
            hit.append([i,kind,rec["common_projective_degree"]])
        if paid==6:
            break
    report("fixed group order result",{"group_choices":4,"groups_evaluated":seen,
        "groups_shared_divisor":hit,"lower_charge":paid,
        "exhausted_by_universal_divisors":paid==6,
        "role_periods_otherwise_unscreened":paid!=6,
        "finite_guard_zero_or_infinity_dropped":0})
    report("unchanged complements",{"selected_sha256":fhash,**carry})
    print("No relative extension, actual single-role scan, fifth, jet, lift, or f95 exclusion.")


if __name__=="__main__":
    main()
