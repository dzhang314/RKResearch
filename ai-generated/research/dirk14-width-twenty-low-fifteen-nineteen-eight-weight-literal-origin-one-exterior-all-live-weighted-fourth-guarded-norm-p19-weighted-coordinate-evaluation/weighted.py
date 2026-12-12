#!/usr/bin/env python3
"""Unrun weighted-coordinate slice evaluations only."""

import csv
import json
from hashlib import sha256
from itertools import product
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_poly_ctx

P=19
Q=P**3
AXIS=Q-1
CAP=6361
SLICES=24
STRIDE=95
NAMES=("S1","Sr","Su","Ssum","Sprod")
LIMITS=(6360,CAP,CAP,CAP,CAP)
EMPTY="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
SMALL="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-weighted-coordinate-small-values"
COMPLETE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-complete"
RAW="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-reconstruction-receipt"
PINS={
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-complete": "683cb57f0747bb36acea455d38e303b08369f5dbe9ebf2a627dafae948997502",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-reconstruction-receipt": "307ece3912d794e8c2730254cdbb9b5caf7880b31eb6c915a451e3d984f12f1a",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-weighted-coordinate-small-values": "33812c16f1208c56327283bf41475570ff45262ffc1c75ba9a25bbec8b00ecf7"
}
SMALL_SOURCE="c3ddf26aaf407c807f89869e69fa78cbf71fa7c3a93b91377df9e0408dbdcb8c"
SMALL_STDOUT="85118ee74a522ef1433e841dfcbb6c51c224b6d25e34d7cbc0172781dd6ee3b0"
SMALL_VALUE_HASH="87355b2ffc46503c6b60667afeef3443a8b9918de5f358bf219cc4fa083dcc47"
SCHEDULE="0a22139bc26a77c0c9621941046efc0f2cf5f033f9bf185a1ba7cbf9d8af226e"
RAW_STDOUT="d0484f4598fd6144ae6e7b5648c77f374114fb70939b9caca2fbda9257120e7d"
RAW_COEFFICIENTS="045518daa8167fa38ec445213c3ecb8c1655d88ae2e9de043110bbe842afd69c"
IMPORTED=((0,0,2),(0,0,9),(0,0,14),(0,0,17))


def sha(x):
    return sha256(x).hexdigest()


def jtext(x):
    return json.dumps(x,ensure_ascii=True,separators=(",",":"))


def hashrows(a):
    return sha(jtext(a).encode("ascii"))


def independent_ids():
    return tuple((a,b,c) for a,b,c in product(range(P),range(P),range(1,P))
                 if all((((z+a)*z+b)*z+c)%P for z in range(P)))


def load_inputs():
    own=Path(__file__).resolve().parent
    pin=own/"PINNED.tsv"
    rows=pin.read_text().splitlines()
    assert rows[0]=="packet\tmanifest_sha256" and len(rows)==4
    assert dict(row.split("\t") for row in rows[1:])==PINS
    roots=tuple(Path(s).resolve() for s in
                environ.get("RK_M5_INPUT_ROOTS",str(own.parent)).split(pathsep))
    def locate(d,h):
        return next(root/d for root in roots if (root/d/"SHA256SUMS").is_file()
                    and sha((root/d/"SHA256SUMS").read_bytes())==h)
    folders={d:locate(d,h) for d,h in PINS.items()}
    verify_lines=[d+" "+str(len((folders[d]/"SHA256SUMS").read_text().splitlines()))
                  for d in (row.split("\t")[0] for row in rows[1:])]
    verify_lines+=["Verified 3 direct mathematical endpoint manifests and all entries."]
    small_path=folders[SMALL]/"weights.py"
    code=small_path.read_bytes()
    assert sha(code)==SMALL_SOURCE
    ns={"__name__":"checked_small_weight_values","__file__":str(small_path)}
    exec(compile(code,str(small_path),"exec"),ns)
    nc,c0,disc,previous,V,G,eng,j7,j6=ns["checked_inputs"]()
    small=folders[SMALL]/"expected.txt"
    tab=small.read_bytes()
    assert sha(tab)==SMALL_STDOUT and (folders[SMALL]/"expected.stderr").read_bytes()==b""
    old=[json.loads(line[15:]) for line in tab.decode("ascii").splitlines()
         if line.startswith("weighted value ")]
    assert [tuple(z["parameter"]) for z in old]==list(IMPORTED)
    assert hashrows(old)==SMALL_VALUE_HASH
    imported={tuple(z["parameter"]):z for z in old}
    counts={tuple(k):v[2] for k,v in ns["SAMPLES"].items()}
    assert tuple(counts)==IMPORTED and sum(counts.values())==116
    complete=folders[COMPLETE]/"SLICES.tsv"
    schedule=complete.read_bytes()
    assert sha(schedule)==SCHEDULE
    slots=tuple(csv.DictReader(schedule.decode("ascii").splitlines(),delimiter="\t"))
    assert len(slots)==SLICES and sum(int(q["group_reps"]) for q in slots)==67936
    for i,row in enumerate(slots):
        assert (row["slice"],row["parameters"],row["roles"],row["residual_roles"])==(
            str(i),str(STRIDE),"39900","0")
    raw=(folders[RAW]/"expected-reconstruction.txt").read_bytes()
    assert sha(raw)==RAW_STDOUT
    original,=[json.loads(line[13:]) for line in raw.decode("ascii").splitlines()
               if line.startswith("coefficients ")]
    assert len(original)==6721 and original[-1]==3 and original[0]==13
    assert hashrows(original)==RAW_COEFFICIENTS and all(type(a) is int and 0<=a<P for a in original)
    # Load only existing audited helpers, never the parent's entry points.
    old_g=locate(ns["GROUP"],ns["PINS"][ns["GROUP"]])
    gsrc=ns["extract"](old_g,"baseline.py",ns["GROUP_SOURCE"],
                     ("key","prime_coordinate","field_parameters"))
    gsrc.update(product=product,SLICES=SLICES,STRIDE=STRIDE)
    old_v=locate(ns["VALUES"],ns["PINS"][ns["VALUES"]])
    E=V["fixed_field"]()
    RF=fq_default_poly_ctx(E)
    params=gsrc["field_parameters"](E)
    ids=independent_ids()
    assert len(ids)==2280 and tuple(sorted(params))==ids and set(IMPORTED).issubset(ids[:STRIDE])
    for i,row in enumerate(slots):
        ss=ids[i*STRIDE:(i+1)*STRIDE]
        assert tuple(map(int,row["first"].split(",")))==ss[0]
        assert tuple(map(int,row["last"].split(",")))==ss[-1]
    return {"manifest":sha((own/"SHA256SUMS").read_bytes()),"verify_lines":verify_lines,
            "V":V,"G":G,"eng":eng,"small":ns,"j7":j7,"j6":j6,"E":E,"RF":RF,"params":params,"ids":ids,
            "imported":imported,"counts":counts,"previous":previous,"schedule":slots,
            "old_norm":RF(original),"new_norm":RF(nc),"C0":RF(c0),"disc":RF(disc),"raw_transform_path":old_v}


def weights_of(F,nodes,role):
    r,u,a,b=(nodes[i] for i in role)
    return F(1),r,u,a+b,a*b


def next_role(role,move):
    r,u,a,b=(move[i] for i in role)
    return r,u,min(a,b),max(a,b)


def structural_value(I,F,R,M,H,guard,nodes,idx,role,direct):
    r,u,a,b=(nodes[i] for i in role)
    # On this checked cubic grid the padded pair is nonzero, so at least
    # one leading cubic coefficient is live. The other may lose degree.
    assert max(M.degree(),H.degree())==3,(idx,role,M.degree(),H.degree())
    old=I["V"]["role_value"](I["eng"],F,R,M,H,guard,r,u,a,b,idx,role,direct)
    den=r*r*(u-a)*(u-b)
    assert old!=0 and den!=0,("unpaid structural factor",idx,role)
    return old,old/den,weights_of(F,nodes,role)


def grouped_eval(I,F,R,nodes,move,idx,orbits):
    oldprod=F(1)
    prod=F(1)
    sums=[F(0) for _ in NAMES]
    explicit=covered=0
    G=I["G"]
    for orbit in orbits:
        ir,T=orbit[0]
        M,H,guard,S=G["group_forms"](R,tuple(nodes[i] for i in T),nodes[ir])
        oo=F(1)
        pp=F(1)
        ss=[F(0) for _ in NAMES]
        for j,iu in enumerate(T):
            ia,ib=(k for k in T if k!=iu)
            old,q,w=structural_value(I,F,R,M,H[j],guard*S[j],nodes,idx,(ir,iu,ia,ib),False)
            assert q!=0
            explicit+=1
            covered+=len(orbit)
            oo*=old
            pp*=q
            inv=1/q
            ss=[a+b*inv for a,b in zip(ss,w)]
        o,p,w=oo,pp,ss
        for _ in orbit:
            oldprod*=o
            prod*=p
            sums=[a+b for a,b in zip(sums,w)]
            o,p,w=o**Q,p**Q,[v**Q for v in w]
        assert (o,p,w)==(oo,pp,ss)
    assert explicit==3*len(orbits) and covered==420 and prod!=0 and oldprod!=0
    return oldprod,prod,tuple(prod*s for s in sums),len(orbits),explicit


def expanded_eval(I,F,R,nodes,move,idx,orbits):
    """Normalize at group reps, then independently sum the full role list."""
    bank={}
    explicit=0
    eng=I["eng"]
    for orbit in orbits:
        ir,T=orbit[0]
        seed={}
        for iu in T:
            ia,ib=(i for i in T if i!=iu)
            role=(ir,iu,ia,ib)
            M,H,g=eng["homogeneous"](R,(nodes[ia],nodes[ib],nodes[iu]),nodes[ir])
            old,q,w=structural_value(I,F,R,M,H,g,nodes,idx,role,True)
            assert q!=0 and old!=0 and w==weights_of(F,nodes,role)
            seed[role]=(old,q)
            explicit+=1
        for role,(old,q) in seed.items():
            for ir2,T2 in orbit:
                assert role[0]==ir2 and tuple(sorted(role[1:]))==T2 and role not in bank
                assert q!=0 and old!=0
                bank[role]=(old,q,weights_of(F,nodes,role))
                role=next_role(role,move)
                old,q=old**Q,q**Q
            # A group can return with a different third label; compare that
            # exact seed, not the original third's numerical value.
            assert role in seed and seed[role]==(old,q)
    assert len(bank)==420 and explicit==3*len(orbits)
    ordered=[bank[k] for k in sorted(bank)]
    prefixes=[F(1)]
    oldprod=F(1)
    for old,q,w in ordered:
        oldprod*=old
        prefixes.append(prefixes[-1]*q)
    tail=F(1)
    sums=[F(0) for _ in NAMES]
    for (_,q,w),head in zip(reversed(ordered),reversed(prefixes[:-1])):
        z=head*tail
        sums=[a+k*z for a,k in zip(sums,w)]
        tail*=q
    assert tail==prefixes[-1] and tail!=0 and oldprod!=0
    return oldprod,tail,tuple(sums),len(orbits),explicit


def validate_value(I,value,idx):
    E,V=I["E"],I["V"]
    assert set(value)=={"parameter","coordinates","shape","field_degree","old_norm","structural_norm","weighted_sums"}
    assert value["parameter"]==list(idx)
    t=I["params"][idx]
    assert value["coordinates"]==list(V["key"](t))
    shape=value["shape"]
    assert shape==sorted(shape) and sum(shape)==7 and all(type(x) is int and x>=1 for x in shape)
    from math import lcm
    assert value["field_degree"]==3*lcm(*shape) and value["field_degree"] in (3,6,9,12,15,18,21,30,36)

    def scalar(c):
        assert type(c) is list and len(c)<=3 and all(type(z) is int and 0<=z<P for z in c)
        x=E(c) if c else E(0)
        assert list(V["key"](x))==c
        return x
    old,new=(scalar(value[k]) for k in ("old_norm","structural_norm"))
    v0,vd=I["C0"](t),I["disc"](t)
    assert old!=0 and new!=0 and v0!=0 and vd!=0
    assert old==I["old_norm"](t) and new==I["new_norm"](t)==old/(v0**120*vd**20)
    assert type(value["weighted_sums"]) is list and len(value["weighted_sums"])==5
    return tuple(scalar(c) for c in value["weighted_sums"])


def compute_value(I,idx,direct,fields,groups,rec):
    E,V,G=I["E"],I["V"],I["G"]
    t=I["params"][idx]
    F,R,nodes,move,shape,m,t1,img=G["split_hull"](E,t,I["j7"],I["j6"],fields)
    assert t1!=0 and t1**Q==t1
    d=3*m
    orbits=G["group_orbits"](move,groups)
    if m not in rec:
        rec[m]=V["inverse_minor_once"](F,img,d)
    if direct:
        old,n,weighted,ng,explicit=expanded_eval(I,F,R,nodes,move,idx,orbits)
    else:
        old,n,weighted,ng,explicit=grouped_eval(I,F,R,nodes,move,idx,orbits)
    assert ng==len(orbits) and explicit==3*ng
    pull=lambda x:list(V["key"](V["restrict_value"](E,x,d,rec[m])))
    row={"parameter":list(idx),"coordinates":list(V["key"](t)),"shape":list(shape),
         "field_degree":d,"old_norm":pull(old),"structural_norm":pull(n),
         "weighted_sums":[pull(x) for x in weighted]}
    return row,ng


def footer(I,i,rows):
    gs=sum(z["groups"] for z in rows)
    imports=sum(z["imported"] for z in rows)
    nnew=sum(z["groups"] for z in rows if not z["imported"])
    assert len(rows)==STRIDE and gs==int(I["schedule"][i]["group_reps"])
    assert imports==(4 if i==0 else 0) and nnew==gs-(116 if i==0 else 0)
    return {"slice":i,"parameters":STRIDE,"represented_roles":420*STRIDE,"groups":gs,
            "new_groups":nnew,"computed_role_values":3*nnew,
            "new_role_slots":420*(STRIDE-imports),"imported":imports,
            "rows_sha256":hashrows(rows)}


def slice_eval(I,i,direct):
    which=I["ids"][i*STRIDE:(i+1)*STRIDE]
    fields={};orbits={};rec={}
    rows=[]
    print("weighted slice "+jtext({"slice":i,"weights":NAMES,"parameters":STRIDE}),flush=True)
    for idx in which:
        imported=idx in I["imported"]
        if imported:
            assert i==0
            value,ng=I["imported"][idx],I["counts"][idx]
        else:
            value,ng=compute_value(I,idx,direct,fields,orbits,rec)
        assert 1<=ng<=140
        validate_value(I,value,idx)
        r={"groups":ng,"imported":imported,"value":value}
        rows.append(r)
        print("weighted row "+jtext(r),flush=True)
    print("complete "+jtext(footer(I,i,rows)))


if __name__=="__main__":
    assert len(argv)==3 and argv[1] in ("values","direct")
    assert argv[2] in tuple(str(i) for i in range(SLICES))
    I=load_inputs()
    slice_eval(I,int(argv[2]),argv[1]=="direct")
