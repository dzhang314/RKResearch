#!/usr/bin/env python3
"""Single four-parameter weighted-norm value pilot; no interpolation or CRT."""

import ast
import json
from hashlib import sha256
from itertools import combinations
from math import comb, lcm
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx

P = 19
Q = P**3
FIXED = (2,0,0,1)
ALLOWED = (1,2,3,4,5,6,7,10,12)
NORM = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division"
VALUES = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-preflight"
GROUP = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-grouped-baseline"
TWO = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight"
CMP = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm"
PINS = {
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm": "b0f149426965e78bd56daa3d39c60937237b21c5a8ff8a37fbe5db6c00f361c5",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-grouped-baseline": "4da7bc5ae36a12a114c7f1fd25ea04a706425fc95b4da98cff32f6d26395f211",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-preflight": "b3fb45aad97ea12f0fa2509d37437e3c198fb0fd6a1f80a27d9e39bf5bca5f27",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division": "df0e84da9c6a6e03b70341f1a458eb0796fc92d81b97ef5201a1cbb7bfcd4485",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight": "b680a708842d4b69bc318cc3ee53c4a0b324ded71c5328eb453ec55418376beb"
}
NORM_STDOUT = "6fa4f99abf84b3d2e4361b283dbb3f90f01560215abb8dfba24e65e97b67667a"
OLD_STDOUT = "a249de2ed57e1eb228bf3a966a6c8af85bad6257fe5ead73e846cb55cfa6feb2"
NORM_COEF = "823ab35700a7576bcf06a1a592d205d6461345856f8017750a0bd45d87059628"
GROUP_SOURCE = "8dd09af46024f9a406a1f1f1475abe9a2ae26437fc0239bb98a959dbd06fc20e"
VALUE_SOURCE = "7fcf89176de87df117b1f27d81a1d3fb9780d474cbf3e1a2b897d2c9d781ef93"
TWO_SOURCE = "d7e02d696b8a17eb26338cc27cffc865956f9cf0615e15de053a0ed97ca61bc0"
CMP_SOURCE = "a936c5e6a84413405bb92cb93da4ca597590d2d445654a6d62586eabf9c930ef"
SAMPLES = {
    (0,0,2): ((3,4),36,14),
    (0,0,9): ((7,),21,20),
    (0,0,14): ((1,1,2,3),18,34),
    (0,0,17): ((1,3,3),9,48),
}


def sha(x):
    return sha256(x).hexdigest()


def jtext(x):
    return json.dumps(x,ensure_ascii=True,separators=(",",":"))


def extract(folder,name,h,names):
    q = (folder/name).read_bytes()
    assert sha(q) == h
    body = [n for n in ast.parse(q).body if isinstance(n,ast.FunctionDef) and n.name in names]
    assert len(body)==len(names) and {n.name for n in body}==set(names)
    ds={"P":P,"Q":Q,"QREL":Q,"FIXED":FIXED,"ALLOWED":ALLOWED,
        "combinations":combinations,"lcm":lcm,"comb":comb,
        "fq_default_ctx":fq_default_ctx,"fq_default_poly_ctx":fq_default_poly_ctx,
        "fmpz_mod_poly_ctx":fmpz_mod_poly_ctx}
    exec(compile(ast.Module(body=body,type_ignores=[]),str(folder/name),"exec"),ds)
    return ds


def checked_inputs():
    here=Path(__file__).resolve().parent
    lines=(here/"PINNED.tsv").read_text().splitlines()
    assert len(lines)==6 and lines[0]=="packet\tmanifest_sha256"
    assert dict(row.split("\t") for row in lines[1:])==PINS
    roots=tuple(Path(r).resolve() for r in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    dirs={d:next(root/d for root in roots if (root/d/"SHA256SUMS").is_file()
                 and sha((root/d/"SHA256SUMS").read_bytes())==pin) for d,pin in PINS.items()}
    n=(dirs[NORM]/"expected.txt").read_bytes()
    old=(dirs[VALUES]/"expected-values.txt").read_bytes()
    assert sha(n)==NORM_STDOUT and sha(old)==OLD_STDOUT
    assert (dirs[NORM]/"expected.stderr").read_bytes()==b""

    def parsed(prefix):
        s,=[line[len(prefix):] for line in n.decode("ascii").splitlines() if line.startswith(prefix)]
        return json.loads(s)
    N=parsed("coefficients ")
    assert len(N)==6361 and N[-1]==18 and N[0]==10
    assert all(type(v) is int and 0<=v<P for v in N) and sha(jtext(N).encode("ascii"))==NORM_COEF
    c,disc=parsed("C0 coefficients "),parsed("monic-hull discriminant coefficients ")
    assert c==[5,17] and disc==[7,10,5,4,17,3,0,0,17,3,2,4,6]
    samples={}
    for line in old.decode("ascii").splitlines():
        if line.startswith("sample "):
            row=json.loads(line[7:])
            idx=tuple(row[0])
            assert idx not in samples
            samples[idx]=row
    assert len(samples)==16 and all(k in samples for k in SAMPLES)
    V=extract(dirs[VALUES],"norm_preflight.py",VALUE_SOURCE,
              ("key","fixed_field","deterministic_sample_parameter","det3","padded_direct","pad",
               "inverse_minor_once","restrict_value","poly_coords","checked_ratio","role_value"))
    G=extract(dirs[GROUP],"baseline.py",GROUP_SOURCE,
              ("key","mul_all","split_hull","group_orbits","group_forms"))
    eng=extract(dirs[TWO],"preflight.py",TWO_SOURCE,("integrate","multiplied","homogeneous","normalized","sylvester"))
    Jac=extract(dirs[CMP],"replay.py",CMP_SOURCE,("legendre","jacobi"))
    j7,j6=Jac["jacobi"](7),Jac["jacobi"](6)
    assert (len(j7),len(j6),j7[-1],j6[-1],j7[0],j6[0])==(8,7,6435,1716,-8,7)
    return N,c,disc,samples,V,G,eng,j7,j6


def qvalue(V,eng,F,R,M,H,guard,nodes,idx,role,direct):
    r,u,a,b=(nodes[i] for i in role)
    assert M.degree()==3 and H.degree()==3
    old=V["role_value"](eng,F,R,M,H,guard,r,u,a,b,idx,role,direct)
    extra=r*r*(u-a)*(u-b)
    assert old!=0 and extra!=0,("unpaid structural factor",idx,role)
    return old,old/extra,(F(1),r,u,a+b,a*b)


def grouped_eval(V,G,eng,F,R,nodes,frob,idx,groups):
    orbits=G["group_orbits"](frob,groups)
    old=F(1)
    norm=F(1)
    sums=[F(0) for _ in range(5)]
    covered=explicit=0
    for orbit in orbits:
        ir,T=orbit[0]
        early=tuple(nodes[i] for i in T)
        M,H,g,S=G["group_forms"](R,early,nodes[ir])
        localold=localnorm=F(1)
        ls=[F(0) for _ in range(5)]
        for k,iu in enumerate(T):
            ia,ib=(j for j in T if j!=iu)
            prev,q,weights=qvalue(V,eng,F,R,M,H[k],g*S[k],nodes,idx,(ir,iu,ia,ib),False)
            assert q!=0
            inverse=1/q
            localold*=prev
            localnorm*=q
            ls=[x+w*inverse for x,w in zip(ls,weights)]
            explicit+=1
            covered+=len(orbit)
        oo,no,ss=localold,localnorm,ls[:]
        for _ in orbit:
            old*=oo
            norm*=no
            sums=[x+s for x,s in zip(sums,ss)]
            oo,no,ss=oo**Q,no**Q,[x**Q for x in ss]
        assert oo==localold and no==localnorm and ss==ls
    assert covered==420 and explicit==3*len(orbits) and old!=0 and norm!=0
    return old,norm,tuple(norm*s for s in sums),len(orbits),explicit


def direct_eval(V,eng,F,R,nodes,idx):
    elements=[]
    before=[F(1)]
    old=F(1)
    for ir,r in enumerate(nodes):
        for iu,u in enumerate(nodes):
            if ir==iu:
                continue
            for ia,ib in combinations((i for i in range(7) if i not in (ir,iu)),2):
                M,H,guard=eng["homogeneous"](R,(nodes[ia],nodes[ib],u),r)
                prev,q,weights=qvalue(V,eng,F,R,M,H,guard,nodes,idx,(ir,iu,ia,ib),True)
                assert q!=0
                elements.append((q,weights))
                before.append(before[-1]*q)
                old*=prev
    assert len(elements)==420 and old!=0
    after=F(1)
    sums=[F(0) for _ in range(5)]
    for (q,weights),prefix in zip(reversed(elements),reversed(before[:-1])):
        a=prefix*after
        sums=[x+w*a for x,w in zip(sums,weights)]
        after*=q
    assert after==before[-1] and after!=0
    return old,after,tuple(sums)


def evaluate(cs,t):
    ans=t-t
    for v in reversed(cs):
        ans=ans*t+v
    return ans


def main():
    nc,c0,disc,old_samples,V,G,eng,j7,j6=checked_inputs()
    E=V["fixed_field"]()
    fields={};groups={};rec={}
    rows=[]
    explicit_all=group_count=0
    for idx,(knownshape,knownd,knowngroups) in SAMPLES.items():
        row=old_samples[idx]
        t=V["deterministic_sample_parameter"](E,idx)
        assert list(V["key"](t))==row[1] and tuple(row[3])==knownshape
        assert row[4:]==[knownd,knowngroups,420,[[[3,3],420]]]
        F,R,nodes,frob,shape,m,t1,img=G["split_hull"](E,t,j7,j6,fields)
        assert shape==knownshape and 3*m==knownd and t1!=0 and t1**Q==t1
        if m not in rec:
            rec[m]=V["inverse_minor_once"](F,img,3*m)
        before,norm,z,n_groups,exp=grouped_eval(V,G,eng,F,R,nodes,frob,idx,groups)
        assert n_groups==knowngroups and exp==3*knowngroups
        bb,nn,zz=direct_eval(V,eng,F,R,nodes,idx)
        assert (bb,nn,zz)==(before,norm,z),("weighted-sum discrepancy",idx)
        unembed=lambda x:V["restrict_value"](E,x,3*m,rec[m])
        original,reduced=unembed(before),unembed(norm)
        got=[unembed(x) for x in z]
        assert original==E(row[2]) and original!=0
        v0,vd=evaluate(c0,t),evaluate(disc,t)
        assert v0!=0 and vd!=0
        assert reduced==original/(v0**120*vd**20)==evaluate(nc,t) and reduced!=0
        entry={"parameter":idx,"coordinates":V["key"](t),"shape":shape,"field_degree":3*m,
               "old_norm":V["key"](original),"structural_norm":V["key"](reduced),
               "weighted_sums":[V["key"](a) for a in got]}
        print("weighted value "+jtext(entry),flush=True)
        rows.append(entry)
        group_count+=n_groups
        explicit_all+=exp
    assert len(rows)==4 and group_count==116 and explicit_all==348
    print("complete "+jtext({"parameters":4,"represented_roles_per_mode":1680,
                            "grouped_explicit_roles":348,"raw_explicit_roles":1680,
                            "value_sha256":sha(jtext(rows).encode("ascii"))}))
    print("Grouped inverse sums and direct prefix/suffix sums agree coefficientwise.")
    print("No interpolation, new parameter grid, CRT, rank, K or residue exclusion run.")


if __name__=="__main__":
    assert argv[1:]==[]
    main()
