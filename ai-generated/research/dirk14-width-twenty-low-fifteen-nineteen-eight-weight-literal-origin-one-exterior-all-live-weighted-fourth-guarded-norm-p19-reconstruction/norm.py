#!/usr/bin/env python3
"""Unrun genuine p19 guarded norm reconstruction, explicit slice/ledger modes."""
import csv
import hashlib
import json
from collections import Counter
from itertools import product
from math import lcm
from os import environ, pathsep
from pathlib import Path
import sys

BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-"
PRE=BASE+"guarded-norm-p19-preflight"
COMPLETE=BASE+"cubic-residue-p19-complete"
PRE_MAN="b3fb45aad97ea12f0fa2509d37437e3c198fb0fd6a1f80a27d9e39bf5bca5f27"
COM_MAN="683cb57f0747bb36acea455d38e303b08369f5dbe9ebf2a627dafae948997502"
PRE_SOURCE="7fcf89176de87df117b1f27d81a1d3fb9780d474cbf3e1a2b897d2c9d781ef93"
PRE_VALUES="a249de2ed57e1eb228bf3a966a6c8af85bad6257fe5ead73e846cb55cfa6feb2"
SLICE_TABLE="0a22139bc26a77c0c9621941046efc0f2cf5f033f9bf185a1ba7cbf9d8af226e"
EMPTY="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
SLICES=24
STRIDE=95
P=19
Q=P**3
CAP=6780
sha=lambda b:hashlib.sha256(b).hexdigest()


def jtext(x):
    return json.dumps(x,ensure_ascii=True,separators=(",",":"))


def checked_inputs(here):
    pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
    assert pins=={PRE:PRE_MAN,COMPLETE:COM_MAN}
    roots=tuple(Path(p).resolve() for p in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    def folder(name,h):
        return next(b/name for b in roots if (b/name/"SHA256SUMS").is_file()
                    and sha((b/name/"SHA256SUMS").read_bytes())==h)
    old=folder(PRE,PRE_MAN)
    complete=folder(COMPLETE,COM_MAN)
    src=(old/"norm_preflight.py").read_bytes()
    assert sha(src)==PRE_SOURCE
    old_values=(old/"expected-values.txt").read_bytes()
    assert sha(old_values)==PRE_VALUES
    tsv=(complete/"SLICES.tsv").read_bytes()
    assert sha(tsv)==SLICE_TABLE
    rows=tuple(csv.DictReader(tsv.decode("ascii").splitlines(),delimiter="\t"))
    assert len(rows)==SLICES
    for i,row in enumerate(rows):
        assert (row["slice"],row["parameters"],row["roles"],row["residual_roles"])==(
            str(i),str(STRIDE),"39900","0")
    scope={"__name__":"pinned_guarded_preflight","__file__":str(old/"norm_preflight.py")}
    exec(compile(src,str(old/"norm_preflight.py"),"exec"),scope)
    previous=[json.loads(x[7:]) for x in old_values.decode("ascii").splitlines()
              if x.startswith("sample ")]
    assert len(previous)==16
    pilots={tuple(x[0]):x for x in previous}
    assert len(pilots)==16
    return scope,rows,pilots


def independent_ids():
    ans=tuple((a,b,c) for a,b,c in product(range(P),range(P),range(1,P))
              if all((((x+a)*x+b)*x+c)%P for x in range(P)))
    assert len(ans)==(Q-P)//3==SLICES*STRIDE
    return ans


def planned(E,V):
    G=V["load_shared"]()
    params=G["field_parameters"](E)
    ids=independent_ids()
    assert tuple(sorted(params))==ids
    return G,params,ids


def inspect_row(row,V,E,idx,base_t):
    assert tuple(row[0])==tuple(idx) and tuple(row[1])==V["key"](base_t)
    v=row[2]
    assert isinstance(v,(list,tuple)) and 1<=len(v)<=3 and all(type(x) is int and 0<=x<P for x in v)
    z=E(list(v))
    assert z!=0 and V["key"](z)==tuple(v)
    assert tuple(row[3])==tuple(sorted(row[3]))
    assert sum(row[3])==7 and all(type(d) is int and d>=1 for d in row[3])
    assert row[4] in (3,6,9,12,15,18,21,30,36) and row[4]==3*lcm(*row[3])
    assert 1<=row[5]<=140 and row[6]==420
    cnt=0
    for deg,n in row[7]:
        assert len(deg)==2 and all(type(d) is int and -1<=d<=3 for d in deg) and max(deg)==3
        assert type(n) is int and n>=1
        cnt+=n
    assert cnt==420
    return z


def evaluate_role_group(V,G,E,t,j7,j6,idx,eng,fields,groups,recover,direct):
    F,R,nodes,frob,shape,m,st,img=G["split_hull"](E,t,j7,j6,fields)
    d=3*m
    if m not in recover:
        recover[m]=V["inverse_minor_once"](F,img,d)
    orbits=G["group_orbits"](frob,groups)
    ans=F(1)
    covered=0
    census=Counter()
    for orbit in orbits:
        ir,T=orbit[0]
        early=tuple(nodes[x] for x in T)
        r=nodes[ir]
        M,A,guard,S=G["group_forms"](R,early,r)
        group_value=F(1)
        for pos,iu in enumerate(T):
            ia,ib=(j for j in T if j!=iu)
            z=V["role_value"](eng,F,R,M,A[pos],guard*S[pos],r,nodes[iu],nodes[ia],
                             nodes[ib],idx,(ir,iu,ia,ib),direct)
            group_value*=z
            census[M.degree(),A[pos].degree()]+=len(orbit)
            covered+=len(orbit)
        local=group_value
        for _ in orbit:
            ans*=local
            local=local**Q
        assert local==group_value
    assert ans!=0 and covered==420
    z=V["restrict_value"](E,ans,d,recover[m])
    return (idx,V["key"](t),V["key"](z),shape,d,len(orbits),covered,tuple(sorted(census.items())))


def eval_slice(V,baseline,pilots,i,direct):
    E=V["fixed_field"]()
    G,params,ids=planned(E,V)
    _,eng,j7,j6,known=G["load_inputs"]()
    assert tuple(known)==ids[:16] and set(known)==set(pilots)
    target=ids[STRIDE*i:STRIDE*(i+1)]
    fields={};groups={};recover={}; values=[]
    prev=groups_seen=group_exec=0
    print(f"norm slice {i} of {SLICES}: {len(target)} parameter identifiers",flush=True)
    for idx in target:
        t=params[idx]
        if idx in pilots:
            row=pilots[idx]
            prev+=1
        else:
            row=evaluate_role_group(V,G,E,t,j7,j6,idx,eng,fields,groups,recover,direct)
            group_exec+=row[5]
        inspect_row(row,V,E,idx,t)
        values.append(row)
        groups_seen+=row[5]
        print("value "+jtext(row),flush=True)
    assert len(values)==STRIDE and groups_seen==int(baseline[i]["group_reps"])
    assert prev==(16 if i==0 else 0)
    assert group_exec==groups_seen-(396 if i==0 else 0)
    print("complete "+jtext({"slice":i,"count":STRIDE,"raw_roles":39900,
                            "total_groups":groups_seen,"computed_groups":group_exec,
                            "sealed_prior_rows":prev,"values_sha256":sha(jtext(values).encode("ascii"))}))


def parse_dual(directory,manifest,V,baseline,pilots,E,params,ids):
    """Read only full successful, byte-identical sequential slice receipts."""
    assert directory.is_dir()
    ix=json.loads((directory/"PAIRS.json").read_text())
    assert ix["manifest_sha256"]==manifest and len(ix["slices"])==SLICES
    collected=[]
    all_hashes=[]
    for i,entry in enumerate(ix["slices"]):
        assert entry["slice"]==i and entry["exit_codes"]==[0,0]
        assert entry["stderr_sha256"]==[EMPTY,EMPTY]
        logs=[]
        for m in ("values","direct"):
            name=f"slice-{i:02d}-{m}"
            data=(directory/(name+".stdout")).read_bytes()
            err=(directory/(name+".stderr")).read_bytes()
            assert sha(data)==entry["stdout_sha256"] and sha(err)==EMPTY and err==b""
            logs.append(data)
        assert logs[0]==logs[1]
        lines=logs[0].decode("ascii").splitlines()
        assert len(lines)==STRIDE+5
        assert set(lines[:2])=={PRE+" 6",COMPLETE+" 5"}
        assert lines[2]=="Verified 2 direct mathematical endpoint manifests and all entries."
        assert lines[3]==f"norm slice {i} of {SLICES}: {STRIDE} parameter identifiers"
        part=[]; groups=0; imported=0
        for j,pos in enumerate(range(4,4+STRIDE)):
            assert lines[pos].startswith("value ")
            row=json.loads(lines[pos][6:])
            idx=ids[i*STRIDE+j]
            z=inspect_row(row,V,E,idx,params[idx])
            if idx in pilots:
                assert row==pilots[idx]
                imported+=1
            part.append(row)
            groups+=row[5]
            collected.append((idx,params[idx],z))
        assert lines[-1].startswith("complete ")
        footer=json.loads(lines[-1][9:])
        assert groups==int(baseline[i]["group_reps"]) and imported==(16 if i==0 else 0)
        assert footer=={"slice":i,"count":STRIDE,"raw_roles":39900,
                        "total_groups":groups,"computed_groups":groups-(396 if i==0 else 0),
                        "sealed_prior_rows":imported,"values_sha256":sha(jtext(part).encode("ascii"))}
        all_hashes.append(entry["stdout_sha256"])
    assert tuple(r[0] for r in collected)==ids
    assert len(collected)==2280
    return collected,sha(jtext(all_hashes).encode("ascii"))


def reconstruct(V,baseline,pilots,directory,manifest):
    E=V["fixed_field"]()
    R=V["fq_default_poly_ctx"](E)
    X=R.gen()
    G,params,ids=planned(E,V)
    selected,ledger_hash=parse_dual(directory,manifest,V,baseline,pilots,E,params,ids)
    vals={}
    for idx,t,z in selected:
        u=t;v=z
        for _ in range(3):
            assert u**P!=u
            k=V["key"](u)
            assert k not in vals
            vals[k]=(u**P-u)*v
            u=u**P
            v=v**P
        assert u==t and v==z
    assert len(vals)==Q-P
    for j in range(P):
        k=V["key"](E(j))
        assert k not in vals
        vals[k]=E(0)
    assert len(vals)==Q and vals[V["key"](E(0))]==0
    w=V["primitive_axis"](E)
    axis=V["powers"](w,Q-1)
    assert len({V["key"](x) for x in axis})==Q-1 and axis[-1]*w==1
    sample=[vals[V["key"](x)] for x in axis]
    inv=1/w
    a=V["inverse_bluestein"](R,sample,inv)
    b=[-v for v in V["mixed_dft"](sample,inv)]
    assert len(a)==len(b)==Q-1 and a==b
    assert a[0]==0 and all(v**P==v for v in a)
    assert all(v==0 for v in a[CAP+P+1:])
    H=R(a)
    W,rem=divmod(H,X**P-X)
    assert rem.is_zero() and W.degree()<=CAP
    assert not W.is_zero() and W[0]!=0
    # Exact Horner/library evaluation of the reconstructed quotient at every
    # already supplied representative, independently of the inverse transforms.
    assert all(W(t)==z for idx,t,z in selected)
    coeff=[G["prime_coordinate"](E,W[j]) for j in range(W.degree()+1)]
    norm_digest=sha(jtext(coeff).encode("ascii"))
    print("full ledger "+ledger_hash)
    print("reconstruction "+jtext({"grid":Q,"cubic_representatives":len(selected),"H_degree":H.degree(),
                                  "degree":W.degree(),"leader":coeff[-1],"constant":coeff[0],
                                  "norm_sha256":norm_digest}))
    print("coefficients "+jtext(coeff))
    print("Both exact inverse transforms agree; all supplied representative values verified independently.")
    print("No degree-four gcd, factorization or root scan performed.")


def main():
    here=Path(__file__).resolve().parent
    args=sys.argv[1:]
    assert len(args)==2 and args[0] in ("values","direct","reconstruct")
    V,baseline,pilots=checked_inputs(here)
    if args[0]=="reconstruct":
        reconstruct(V,baseline,pilots,Path(args[1]).resolve(strict=True),
                    sha((here/"SHA256SUMS").read_bytes()))
    else:
        assert args[1].isdigit() and 0<=int(args[1])<SLICES
        eval_slice(V,baseline,pilots,int(args[1]),args[0]=="direct")


if __name__=="__main__":
    main()
