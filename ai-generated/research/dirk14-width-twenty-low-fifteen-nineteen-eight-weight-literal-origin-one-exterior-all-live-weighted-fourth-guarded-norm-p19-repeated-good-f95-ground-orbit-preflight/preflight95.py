#!/usr/bin/env python3
"""f95 ground-only type and index orbit budgets; no role formulas or fields."""

import ast
import json
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb, lcm
from os import environ,pathsep
from pathlib import Path
from sys import argv

from flint import nmod_poly

P,D=19,95
Q=P**D
PREFIX="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-"
GEN=PREFIX+"repeated-good-f11-type-preflight"
BASE=PREFIX+"repeated-good-f12-ground-type-preflight"
CLOSED=PREFIX+"repeated-good-f12-shared-ordinary-fifth"
PINS={
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f11-type-preflight": "fb8dc722593ecfe3a63b2968713b28bc1432d45b508a7cc04da4e6c9615e14e8",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-ground-type-preflight": "e5a29e158a693bc5b19a2839c488044b7a2c0ccf01fdcfcfeef24c512f2a17fe",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-shared-ordinary-fifth": "10360a3d7f47d0182bb27101df9fefe9453f7d46910e6b898da3d96b32654297",
}
BASE_OUT="2e20cb0b05d4cfa13e992214f097e9ab1710bd93b26c2609fceba3bc58e6c216"
BASE_SRC="5f6c035656f465c0a108cb798b3041ec3afc7fd85a59e1a79c17e90ecff8ce48"
GEN_SRC="8fdd937f63fa4cded7d2bd98f3616bb3b47f2edbc42c77a3fcd3d44271e50ea7"
CLOSED_OUT="42bfb92b0d3f1568b5d6734453654d46d985247f4f0091faa07412391abb921c"
RAW="0d6952956699c1c602d575d11b4cd11b43e0149d1af8f73a259dd524453478f4"
JOINED="a0139ec78c3018a57ded8d1fac495331aa30be02d836a9b221a4aa63d98202c2"
PRIME="1ca00bb5872f9c043767839d1f96d9af22fc1e8bfb14ba81b643e27006929962"
A0=nmod_poly([],P)
A1=nmod_poly([1],P)
T=nmod_poly([0,1],P)


def req(q,msg,detail=None):
    if not q:
        raise ValueError((msg,detail))


def sha(x):
    return sha256(x).hexdigest()


def js(x):
    return json.dumps(x,ensure_ascii=True,separators=(",",":"))


def hs(x):
    return sha(js(x).encode("ascii"))


def emit(s,x):
    print(s+" "+js(x),flush=True)


def only(ls,tag):
    s,=[t[len(tag):] for t in ls if t.startswith(tag)]
    return json.loads(s)


def co(p):
    return [int(p[i]) for i in range(p.degree()+1)]


def expect_poly(row,name,deg,digest):
    a=row["coefficients"]
    req(row["name"]==name and row["degree"]==deg and row["sha256"]==digest and
        len(a)==deg+1 and a[-1]==1 and all(type(x) is int and 0<=x<P for x in a)
        and hs(a)==digest,"pinned retained polynomial",name)
    return nmod_poly(a,P)


def exact(a,b):
    q,r=divmod(a,b)
    req(not r and q*b==a,"exact ground division")
    return q


def local_inputs():
    own=Path(__file__).resolve().parent
    l=(own/"PINNED.tsv").read_text().splitlines()
    req(l[0]=="packet\tmanifest_sha256" and len(l)==len(PINS)+1,"exact pin header")
    req(dict(s.split("\t") for s in l[1:])==PINS,"exact pin rows")
    roots=tuple(Path(x).resolve() for x in
                environ.get("RK_M5_INPUT_ROOTS",str(own.parent)).split(pathsep))
    ds={n:next(r/n for r in roots if (r/n/"SHA256SUMS").is_file()
                and sha((r/n/"SHA256SUMS").read_bytes())==d) for n,d in PINS.items()}
    logs={}
    for n,dig in ((BASE,BASE_OUT),(CLOSED,CLOSED_OUT)):
        v=(ds[n]/"expected.txt").read_bytes()
        req(sha(v)==dig and (ds[n]/"expected.stderr").read_bytes()==b"","exact replay receipt",n)
        logs[n]=v.decode("ascii").splitlines()
    pol=[json.loads(x[11:]) for x in logs[BASE] if x.startswith("polynomial ")]
    req(len(pol)==7,"complete f12 ledger")
    q=expect_poly(pol[2],"prime-field exclusion factor in raw complement",24,PRIME)
    raw=expect_poly(pol[5],"raw other support if f12 isolated, not removed",594,RAW)
    joined=expect_poly(pol[6],"joined other support if f12 isolated, not removed",570,JOINED)
    req(raw==q*joined and q.gcd(joined)==A1,"raw/joined separation")
    req(only(logs[CLOSED],"scope ")=={"selected_f12_residue_excluded":True,
           "removed_necessary_residue_mass":72,"raw_necessary_residue_mass":594,
           "separately_joined_necessary_residue_mass":570,"no_unrestricted_bound_change":True},
        "verified f12 exclusion and exact scope")
    carry=only(logs[CLOSED],"preserved complements ")
    req(carry["raw_other_degree"]==594 and carry["raw_other_sha256"]==RAW and
        carry["joined_other_degree"]==570 and carry["joined_other_sha256"]==JOINED,
        "verified f12 closure links exact arrays")
    d=joined.gcd(joined.derivative())
    f=exact(joined,d)
    req(f.degree()==D and f.gcd(f.derivative())==A1 and joined==f**6 and d==f**5,
        "exact sixth power of one degree-95 parameter factor")
    x=T
    for j in range(1,D+1):
        x=pow(x,P,f)
        if j in (5,19):
            req(f.gcd(x-T)==A1,"proper-degree Frobenius gcd",j)
    req(x==T,"degree-95 Frobenius identity")

    s=(ds[BASE]/"preflight12.py").read_bytes()
    req(sha(s)==BASE_SRC,"verified ground engine source")
    tree=ast.parse(s)
    source=ds[GEN]/"preflight11.py"
    gs=source.read_bytes()
    req(sha(gs)==GEN_SRC,"verified integer Jacobi generator source")
    names={"legendre","jacobi"}
    fn=[n for n in ast.parse(gs).body if isinstance(n,ast.FunctionDef) and n.name in names]
    cls,=[n for n in tree.body if isinstance(n,ast.ClassDef) and n.name=="GroundQuotientSeptic"]
    allowed={"__init__","trim","minus","plus_constant","ax","mod_w","power",
             "compose","p_twist","prem","gcd_degree","enc"}
    cls.body=[m for m in cls.body if isinstance(m,ast.FunctionDef) and m.name in allowed]
    req(len(fn)==2 and {n.name for n in fn}==names and
        len(cls.body)==len(allowed) and {m.name for m in cls.body}==allowed,
        "exact ground engine method ingress")
    env={"P":P,"A0":A0,"A1":A1,"nmod_poly":nmod_poly,"req":req,"comb":comb,"co":co}
    exec(compile(ast.Module(body=fn,type_ignores=[]),str(source),"exec"),env)
    exec(compile(ast.Module(body=[cls],type_ignores=[]),str(ds[BASE]/"preflight12.py"),"exec"),env)
    return f,env


def type95(f,env):
    class Engine(env["GroundQuotientSeptic"]):
        def mul(self,a,b):
            req(len(a)<=7 and len(b)<=7,"degree-six residue multiplication")
            self.count+=1
            req(self.count<=1700,"ground type product cap")
            if not a or not b:
                return []
            z=[A0]*(len(a)+len(b)-1)
            for i,c in enumerate(a):
                for j,d in enumerate(b):
                    z[i+j]=z[i+j]+self.ax(c,d)
            return self.mod_w(z)

    e=Engine(f,env["jacobi"](7),env["jacobi"](6))
    derivative=e.trim([v*j for j,v in enumerate(e.w) if j])
    req(e.gcd_degree(e.w,derivative)==0,"good square-free residue septic")
    req(Q.bit_length()<=405,"binary q exponent bound")
    xq=e.power(e.x,Q)
    xp=e.power(e.x,P)
    y=e.x
    for _ in range(D):
        y=e.p_twist(y,xp)
    req(y==xq,"exact binary power / 95 semilinear steps")
    w=e.x
    counts={}
    degs=[]
    for j in range(1,8):
        w=e.compose(w,xq)
        d=e.gcd_degree(e.w,e.minus(w,e.x))
        rem=d-sum(i*n for i,n in counts.items() if j%i==0)
        req(rem>=0 and rem%j==0,"relative Frobenius degree counts",(j,rem))
        counts[j]=rem//j
        degs.append(d)
    relative=[j for j in sorted(counts) for _ in range(counts[j])]
    req(relative and sum(relative)==7 and lcm(*relative)<=12,"relative septic shape")
    period=lcm(*relative)
    j=e.x
    for _ in range(period):
        j=e.compose(j,xq)
    req(j==e.x,"exact full Frobenius period")
    w=e.enc(e.w)
    t=e.enc(xq)
    emit("ground septic type",{"relative_degrees":relative,"gcd_degrees":degs,
         "relative_period":period,"septic":w,"septic_sha256":hs(w),"X_to_q":t,"X_to_q_sha256":hs(t),
         "residue_products":e.count,"native_extension_contexts":0,"split_fields":0})
    req(not any(i in relative for i in (5,7)),
        "multiplicity-six consistency diagnostic; all support retained",relative)
    return relative


def orbit_partition(tasks,permute):
    work=set(tasks)
    out=[]
    while work:
        start=min(work)
        seen=[]
        v=start
        while v not in seen:
            req(v in work,"nonoverlapping index orbits",v)
            seen.append(v)
            v=permute(v)
        req(v==start,"exact orbit return")
        work.difference_update(seen)
        out.append(seen)
    return out


def period_budget(counts):
    allowed=sorted((length,mu) for length,n in counts.items() if n and length<=6
                   for mu in range(1,1+6//length))
    out=[]
    def rec(start,left,picked,used):
        if left==0:
            if sum(i for i,m in picked)>=2:
                out.append(picked[:])
            return
        for j in range(start,len(allowed)):
            length,mu=allowed[j]
            price=length*mu
            if price>left or used.get(length,0)>=counts[length]:
                continue
            k=used.copy()
            k[length]=k.get(length,0)+1
            rec(j,left-price,picked+[(length,mu)],k)
    rec(0,6,[],{})
    req(1<=len(out)<=108,"exact finite possible six-order shapes",len(out))
    return out


def group_orbits(relative):
    sig=[]
    for size in relative:
        a=len(sig)
        sig.extend([*range(a+1,a+size),a])
    req(sorted(sig)==list(range(7)),"septic index permutation")
    groups=[(r,abc) for r in range(7)
            for abc in combinations([a for a in range(7) if a!=r],3)]
    roles=[(r,u,a,b) for r in range(7) for u in range(7) if u!=r
           for a,b in combinations([z for z in range(7) if z not in (r,u)],2)]
    pg=lambda a:(sig[a[0]],tuple(sorted(sig[j] for j in a[1])))
    pr=lambda a:(sig[a[0]],sig[a[1]],*sorted((sig[a[2]],sig[a[3]])))
    go=orbit_partition(groups,pg)
    ro=orbit_partition(roles,pr)
    req(len(set(groups))==140 and sum(map(len,go))==140 and len(set(roles))==420
        and sum(map(len,ro))==420,"all group and role indices")
    grouped=Counter()
    derived=Counter()
    fixed_count=0
    for o in go:
        n=len(o)
        r,idx=o[0]
        if n==1:
            fixed_count+=1
        def back(a):
            for _ in range(n):
                a=sig[a]
            return a
        req(back(r)==r and sorted(back(a) for a in idx)==list(idx),"exact return permutation",o[0])
        inner=tuple(sorted(map(len,orbit_partition(idx,back))))
        grouped[(n,inner)]+=1
        for m in inner:
            derived[n*m]+=1
    periods=Counter(map(len,ro))
    req(periods==derived,"independent all-role counts versus group returns")
    opts=period_budget(periods)
    emit("formal orbit census",{"permutation":sig,"group_orbits":len(go),"individual_groups":140,
         "role_orbits":len(ro),"individual_roles":420,"base_fixed_groups":fixed_count,
         "group_returns":[[n,u,m] for (n,u),m in sorted(grouped.items())],
         "role_period_counts":[[n,m] for n,m in sorted(periods.items())],
         "possible_six_order_patterns":opts,"group_orbits_sha256":hs(go),"role_orbits_sha256":hs(ro),
         "actual_role_formula_evaluations":0})


def main():
    req(len(argv)==1,"one ground type only")
    f,env=local_inputs()
    emit("selected f95",{"degree":95,"multiplicity":6,"coefficients":co(f),"coefficients_sha256":hs(co(f))})
    emit("unchanged residue complements",{"raw_degree":594,"raw_sha256":RAW,
         "joined_degree":570,"joined_sha256":JOINED,"separately_excluded_prime_field_mass":24,
         "removed_in_this_preflight":0})
    rel=type95(f,env)
    group_orbits(rel)
    print("No actual pair group, role determinant, fifth companion, native extension, or exclusion evaluated.")


if __name__=="__main__":
    main()
