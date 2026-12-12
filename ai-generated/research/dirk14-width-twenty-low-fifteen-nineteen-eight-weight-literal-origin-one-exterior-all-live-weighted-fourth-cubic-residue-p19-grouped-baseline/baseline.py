#!/usr/bin/env python3
"""Source draft: bounded p19 cubic baseline by endpoint and unordered triple."""

import ast
from itertools import combinations, product
from hashlib import sha256
import json
from math import lcm
from os import environ, pathsep
from pathlib import Path
import sys

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx

P=19
QREL=P**3
PRIME=fmpz_mod_poly_ctx(P)
FIXED=(2,0,0,1)
SLICES=24
STRIDE=95
ALLOWED=(1,2,3,4,5,6,7,10,12)
PILOT=("dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
       "one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot")


def load_inputs():
    own=Path(__file__).resolve().parent
    pins=dict(row.split("\t") for row in (own/"PINNED.tsv").read_text().splitlines()[1:])
    roots=tuple(Path(root).resolve() for root in
                environ.get("RK_M5_INPUT_ROOTS",str(own.parent)).split(pathsep))
    parent=next(r/PILOT for r in roots if (r/PILOT/"SHA256SUMS").is_file() and
                sha256((r/PILOT/"SHA256SUMS").read_bytes()).hexdigest()==pins[PILOT])
    hashes={n:h for h,n in (l.split(maxsplit=1) for l in
                            (parent/"SHA256SUMS").read_text().splitlines())}
    def checked(name):
        b=(parent/name).read_bytes()
        assert sha256(b).hexdigest()==hashes[name]
        return b
    path=str(parent/"pilot.py")
    pil={"__name__":"sealed_pilot","__file__":path}
    exec(compile(checked("pilot.py"),path,"exec"),pil)
    lines=checked("expected.txt").decode().splitlines()
    pref="selected cubic parameter identifiers (a,b,c): "
    row=next(s for s in lines if s.startswith(pref))
    proof=ast.literal_eval(row[len(pref):])
    assert isinstance(proof,tuple) and len(proof)==16 and len(set(proof))==16
    assert "critical cubic parameter identifiers: ()" in lines
    assert "bounded pilot raw roles, role orbit reps, residual raw roles: (6720, 1118, 0)" in lines
    eng,cmp=pil["load_engine"]()
    return pil,eng,cmp["J7"],cmp["J6"],proof


def key(x):
    return tuple(int(k) for k in x.to_list())


def prime_coordinate(E,x):
    u=key(x)
    n=u[0] if u else 0
    assert all(i==0 for i in u[1:]) and x==E(n)
    return n


def field_parameters(E):
    R=fq_default_poly_ctx(E)
    X=R.gen()
    vals={}
    for cs in product(range(P),repeat=3):
        if cs[1:]==(0,0):
            continue
        z=E(list(cs))
        zs=(z,z**P,z**(P**2))
        ks={key(x) for x in zs}
        assert len(ks)==3 and zs[2]**P==z
        if key(z)!=min(ks):
            continue
        f=(X-zs[0])*(X-zs[1])*(X-zs[2])
        idx=tuple(prime_coordinate(E,f[i]) for i in (2,1,0))
        assert idx not in vals
        vals[idx]=z
    assert len(vals)==(QREL-P)//3==SLICES*STRIDE==2280
    return vals


def mul_all(R,seq):
    out=R([1])
    for a in seq:
        out*=a
    return out


def split_hull(E,t,j7,j6,cache):
    B=fq_default_poly_ctx(E)
    W0=B(j7)+B(j6)*t
    assert W0.degree()==7 and W0[0]!=0
    lc,fs=W0.factor()
    assert W0==B([lc])*mul_all(B,[g**e for g,e in fs])
    shape=tuple(sorted(g.degree() for g,e in fs))
    assert sum(shape)==7 and all(e==1 for g,e in fs)
    m=lcm(*shape)
    assert m in ALLOWED
    if m not in cache:
        F=E if m==1 else fq_default_ctx(P,3*m,var="z",fq_type="FQ_NMOD")
        R=fq_default_poly_ctx(F)
        rr=R(list(FIXED)).roots()
        assert len(rr)==3 and all(e==1 for z,e in rr)
        z=E.gen() if m==1 else min((z for z,e in rr),key=key)
        assert R(list(FIXED))(z)==0 and {key(z),key(z**P),key(z**(P**2))}=={key(v) for v,e in rr}
        cache[m]=(F,R,(F(1),z,z*z))
    F,R,up=cache[m]
    cs=key(t)
    assert len(cs)<=3
    t1=sum(up[i]*v for i,v in enumerate(cs))
    X=R.gen()
    W=R(j7)+R(j6)*t1
    dat=W.roots()
    assert len(dat)==7 and all(e==1 and v!=0 for v,e in dat)
    assert W==mul_all(R,[R([W[7]]),*(X-v for v,e in dat)])
    todo={key(v):v for v,e in dat}
    cycles=[]
    while todo:
        w=todo[min(todo)]
        z=w; cycle=[]
        while key(z) in todo:
            cycle.append(todo.pop(key(z)))
            z=z**QREL
        assert z==w
        cycles.append(tuple(cycle))
    cycles.sort(key=lambda c:(len(c),key(c[0])))
    assert tuple(map(len,cycles))==shape
    nodes=tuple(x for c in cycles for x in c)
    where={key(v):i for i,v in enumerate(nodes)}
    frob=tuple(where[key(x**QREL)] for x in nodes)
    assert tuple(sorted(frob))==tuple(range(7))
    return F,R,nodes,frob,shape,m,t1,up[1]


def group_orbits(frob,cache):
    if frob in cache:
        return cache[frob]
    tasks={(r,T) for r in range(7) for T in
           combinations([i for i in range(7) if i!=r],3)}
    assert len(tasks)==140
    output=[]
    while tasks:
        start=min(tasks)
        orbit=[]; here=start
        while here in tasks:
            tasks.remove(here)
            orbit.append(here)
            r,T=here
            here=(frob[r],tuple(sorted(frob[i] for i in T)))
        assert here==start and 1<=len(orbit)<=12
        output.append(tuple(orbit))
    assert sum(map(len,output))==140
    cache[frob]=tuple(output)
    return cache[frob]


def group_forms(R,early,r):
    # Shared M and first three primitive moments; F once per third choice.
    D=R.gen()
    pairs=[]
    for i,u in enumerate(early):
        a,b=(t for j,t in enumerate(early) if i!=j)
        pr=(r-a)*(r-b)
        E=2*pr+2*r*((r-a)+(r-b))
        t1=(u-a)*(u-b)
        t2=2*((u-a)+(u-b))
        L=(3*u-2*r)*t1-u*(r-u)*t2
        B=2*t1+u*t2
        J=D*(-E)+r*pr
        S=J*(r-u)-D*(r*pr)
        V=J*L+D*(r*pr*B)
        pairs.append((S,V))
    M=sum(u*pairs[i][0]*pairs[(i+1)%3][1]*pairs[(i+2)%3][1]
          for i,u in enumerate(early))
    a,b,u=early
    e1=a+b+u
    e2=a*b+a*u+b*u
    e3=a*b*u
    A0,A1,A2=(r**3*pow(j+5,-1,P)-e1*r*r*pow(j+4,-1,P)
              +e2*r*pow(j+3,-1,P)-e3*pow(j+2,-1,P) for j in range(3))
    l0,l1=A2-A1,A0-A1
    tau_r=(r-a)*(r-b)*(r-u)
    Delta=D*(-tau_r*(l0+l1))+r*(A0*A2-A1*A1)
    f=[]
    for i,u in enumerate(early):
        a,b=(v for j,v in enumerate(early) if i!=j)
        c0,c1,c2=(r*r*pow(j+4,-1,P)-r*(a+b)*pow(j+3,-1,P)
                  +a*b*pow(j+2,-1,P) for j in range(3))
        sc=l0*(c1-c0)+l1*(c2-c1)
        Lc=r*l0+u*l1
        S=pairs[i][0]
        A=S*Delta*(D+u-r)*r+D**2*S*(tau_r*Lc)+D**2*(r**3*u*(u-a)*(u-b)*sc)
        f.append(A)
    assert max(M.degree(),*(g.degree() for g in f))<=3
    return M,tuple(f),D*Delta*pairs[0][1]*pairs[1][1]*pairs[2][1],tuple(S for S,V in pairs)


def finite_group(R,M,forms):
    if M.is_zero():
        return any(w.is_zero() or w.degree()>0 for w in forms)
    if M.degree()==0:
        return False
    h=R([1])
    for w in forms:
        h=(h*(w%M))%M
    return M.gcd(h).degree()>0


def normalized_gcd(M,F):
    if M.is_zero() and F.is_zero():
        return None
    g=M.gcd(F)
    return g*(1/g[g.degree()])


def inf_order(M,F):
    ords=[3-w.degree() for w in (M,F) if not w.is_zero()]
    return min(ords) if ords else None


def coords_poly(f):
    return [key(f[i]) for i in range(f.degree()+1)]


def records_in_group(R,nodes,frob,orbit,bank):
    r,t=orbit[0]
    M,forms,guard,S=bank
    finite=finite_group(R,M,forms)
    inf=M[3]==0 and any(g[3]==0 for g in forms)
    if not finite and not inf:
        return []
    out=[]
    for j,u in enumerate(t):
        F=forms[j]
        g=normalized_gcd(M,F)
        oi=inf_order(M,F)
        if g is not None and g.degree()==0 and oi==0:
            continue
        roles=[]
        z=u
        for r2,t2 in orbit:
            assert z in t2
            a,b=(v for v in t2 if v!=z)
            roles.append((r2,z,a,b))
            z=frob[z]
        out.append({"role_orbit":roles, "degree":(M.degree(),F.degree()),
                    "finite_gcd":None if g is None else coords_poly(g),
                    "infinity_order":oi,
                    "physical_guard_reduction":coords_poly(guard*S[j])})
    assert out
    return out


def screen_one(E,t,j7,j6,fields,groups,idx):
    F,R,nodes,frob,shape,m,tex,emb=split_hull(E,t,j7,j6,fields)
    orbits=group_orbits(frob,groups)
    covered=0
    unknown=[]
    for orb in orbits:
        r,T=orb[0]
        early=tuple(nodes[j] for j in T)
        bank=group_forms(R,early,nodes[r])
        unknown.extend(records_in_group(R,nodes,frob,orb,bank))
        covered+=len(orb)*3
    assert covered==420
    flagged=[tuple(x) for d in unknown for x in d["role_orbit"]]
    assert len(set(flagged))==len(flagged)<=420
    row={"parameter":idx,"relative_factor_degrees":shape,"split_degree":3*m,
         "group_orbit_representatives":len(orbits),"covered_roles":covered,
         "residual_roles":len(flagged)}
    print("parameter",json.dumps(row,separators=(",",":")),flush=True)
    if unknown:
        mod=F.modulus()
        fiber={"parameter":idx,"field_modulus":[int(mod[j]) for j in range(mod.degree()+1)],
               "fixed_generator_image":key(emb),"parameter_value":key(tex),
               "roots":[key(x) for x in nodes],"relative_frobenius":frob,
               "residual":unknown}
        print("residual",json.dumps(fiber,separators=(",",":")),flush=True)
    return row,(F,R,nodes,frob)


def crosscheck(E,params,pil,eng,j7,j6,known):
    fields,groups={},{}
    covered=reps=0
    for idx in known:
        census,data=screen_one(E,params[idx],j7,j6,fields,groups,idx)
        assert census["residual_roles"]==0
        F,R,nodes,frob=data
        count=0
        banks={}
        for role,degree in pil["role_orbits"](frob):
            r,u,a,b=role
            T=tuple(sorted((u,a,b)))
            if (r,T) not in banks:
                banks[r,T]=group_forms(R,tuple(nodes[i] for i in T),nodes[r])
            M,Fs,G,S=banks[r,T]
            k=T.index(u)
            A,B,C,am,bm,cm=eng["normalized"](R,(nodes[a],nodes[b],nodes[u]),nodes[r])
            assert all(s!=0 for s in (am,bm,cm))
            assert A==M*am and B==Fs[k]*bm and C==G*S[k]*cm
            assert A.degree()==B.degree()==3 and eng["sylvester"](A,B,F)!=0
            count+=degree
            reps+=1
        assert count==420 and len(banks)<=140
        covered+=count
    assert covered==6720 and reps==1118
    print("independent normalized/padded crosscheck: all 16 pinned parameters;",
          covered,"raw roles;",reps,"representatives")
    print("No untested parameter examined in crosscheck mode.")


def slice_pass(E,params,j7,j6,i):
    assert 0<=i<SLICES
    fields,groups={},{}
    chosen=sorted(params)[STRIDE*i:STRIDE*(i+1)]
    assert len(chosen)==STRIDE
    print("slice",i,"of",SLICES,"parameter count",len(chosen),flush=True)
    covered=kept=total_groups=0
    for idx in chosen:
        row,_=screen_one(E,params[idx],j7,j6,fields,groups,idx)
        covered+=row["covered_roles"]
        kept+=row["residual_roles"]
        total_groups+=row["group_orbit_representatives"]
    assert covered==STRIDE*420 and total_groups<=STRIDE*140 and len(fields)<=9
    print("slice complete",i,"raw roles",covered,"group orbit reps",total_groups,
          "residual roles",kept,"absolute extension degrees",tuple(3*i for i in sorted(fields)))
    print("A residual is not a root lift; no fifth constraint has been tested in this source.")


def main(argv):
    mode=argv[1:]
    assert mode==["crosscheck"] or (len(mode)==2 and mode[0]=="slice"
                                   and mode[1].isdigit() and 0<=int(mode[1])<SLICES)
    pil,eng,j7,j6,proof=load_inputs()
    modulus=PRIME(list(FIXED))
    assert modulus.is_irreducible()
    E=fq_default_ctx(modulus=modulus,var="u",fq_type="FQ_NMOD")
    params=field_parameters(E)
    assert tuple(sorted(params)[:16])==proof
    if mode[0]=="crosscheck":
        crosscheck(E,params,pil,eng,j7,j6,proof)
    else:
        slice_pass(E,params,j7,j6,int(mode[1]))


if __name__=="__main__":
    main(sys.argv)
