#!/usr/bin/env python3
"""Separate weighted-bank reconstruction from an exact complete paired ledger."""
import json
from hashlib import sha256
from itertools import product
from os import environ, pathsep
from pathlib import Path
from sys import argv

P=19
Q=P**3
AXIS=Q-1
SLICES=24
STRIDE=95
NAMES=("S1","Sr","Su","Ssum","Sprod")
LIMITS=(6360,6361,6361,6361,6361)
EMPTY="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
EVAL="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-weighted-coordinate-evaluation"
EVAL_MANIFEST="0c61cd5723809d8fd087c5d0697892b02d7cdb8cf74bdbeac20ba5cb35a26fe4"
EVAL_SOURCE="9af24df1d1287b73f30cc2aae6ee101a9aaca085d3ba553b299f200b81951c94"


def sha(x):
    return sha256(x).hexdigest()


def jtext(x):
    return json.dumps(x,ensure_ascii=True,separators=(",",":"))


def hashrows(a):
    return sha(jtext(a).encode("ascii"))


def load_evaluation_inputs():
    own=Path(__file__).resolve().parent
    assert (own/"PINNED.tsv").read_text().splitlines()==[
        "packet\tmanifest_sha256",EVAL+"\t"+EVAL_MANIFEST,
    ]
    roots=tuple(Path(s).resolve() for s in
                environ.get("RK_M5_INPUT_ROOTS",str(own.parent)).split(pathsep))
    folder=next(root/EVAL for root in roots if (root/EVAL/"SHA256SUMS").is_file()
                and sha((root/EVAL/"SHA256SUMS").read_bytes())==EVAL_MANIFEST)
    p=folder/"weighted.py"
    code=p.read_bytes()
    assert sha(code)==EVAL_SOURCE
    ns={"__name__":"pinned_evaluation_data","__file__":str(p)}
    exec(compile(code,str(p),"exec"),ns)
    # Only the common input validator is invoked. Neither evaluation mode,
    # nor any of its determinant/value computations, is run.
    I=ns["load_inputs"]()
    assert I["manifest"]==EVAL_MANIFEST
    assert ns["NAMES"]==NAMES and ns["SLICES"]==SLICES and ns["STRIDE"]==STRIDE
    small=I["small"]
    trans=small["extract"](I["raw_transform_path"],"norm_preflight.py",small["VALUE_SOURCE"],
                            ("primitive_axis","powers","triangular","inverse_bluestein","mixed_dft"))
    trans.update(product=product,N=AXIS)
    I.update(validate=ns["validate_value"],row_footer=ns["footer"],transform=trans,
             reconstruction_manifest=sha((own/"SHA256SUMS").read_bytes()))
    return I


def read_paired(I,directory):
    assert directory.is_dir()
    b=json.loads((directory/"PAIRS.json").read_bytes())
    assert set(b)=={"manifest_sha256","slices"} and b["manifest_sha256"]==I["manifest"]
    assert type(b["slices"]) is list and len(b["slices"])==SLICES
    hs=[];full={}
    seen=[]
    groups=newgroups=computed=raw=0
    for i,s in enumerate(b["slices"]):
        assert set(s)=={"slice","exit_codes","stdout_sha256","stderr_sha256"}
        assert s["slice"]==i and s["exit_codes"]==[0,0] and s["stderr_sha256"]==[EMPTY,EMPTY]
        by=[]
        for mode in ("values","direct"):
            prefix=f"slice-{i:02d}-{mode}"
            o=(directory/(prefix+".stdout")).read_bytes()
            e=(directory/(prefix+".stderr")).read_bytes()
            assert not e and sha(e)==EMPTY and sha(o)==s["stdout_sha256"]
            by.append(o)
        assert by[0]==by[1]
        hs.append(s["stdout_sha256"])
        lines=by[0].decode("ascii").splitlines()
        k=len(I["verify_lines"])
        assert lines[:k]==I["verify_lines"] and len(lines)==k+STRIDE+2
        assert lines[k]=="weighted slice "+jtext({"slice":i,"weights":NAMES,"parameters":STRIDE})
        parsed=[]
        for j,txt in enumerate(lines[k+1:-1]):
            assert txt.startswith("weighted row ")
            row=json.loads(txt[13:])
            assert txt=="weighted row "+jtext(row)
            idx=I["ids"][i*STRIDE+j]
            assert set(row)=={"groups","imported","value"} and type(row["imported"]) is bool
            assert row["imported"]==(idx in I["imported"]) and type(row["groups"]) is int and 1<=row["groups"]<=140
            if row["imported"]:
                assert i==0 and row["value"]==I["imported"][idx] and row["groups"]==I["counts"][idx]
            assert idx not in full
            full[idx]=I["validate"](I,row["value"],idx)
            seen.append(idx)
            parsed.append(row)
        end=I["row_footer"](I,i,parsed)
        assert lines[-1]=="complete "+jtext(end)
        groups+=end["groups"];newgroups+=end["new_groups"];computed+=end["computed_role_values"]
        raw+=end["new_role_slots"]
    assert tuple(seen)==I["ids"] and len(full)==2280
    assert (groups,newgroups,computed,raw)==(67936,67820,203460,955920)
    return full,hashrows({"manifest_sha256":I["manifest"],"ordered_stdout_sha256":hs})


def interpolate(I,directory):
    # This stage never calls either value evaluator.
    full,ledger=read_paired(I,directory)
    E,R,V,T=I["E"],I["RF"],I["V"],I["transform"]
    values={}
    for idx in I["ids"]:
        t=I["params"][idx]
        w=full[idx]
        t0,w0=t,w
        for _ in range(3):
            k=V["key"](t)
            assert t**P!=t and k not in values
            values[k]=tuple((t**P-t)*y for y in w)
            t=t**P
            w=tuple(y**P for y in w)
        assert (t,w)==(t0,w0)
    assert len(values)==Q-P
    for j in range(P):
        k=V["key"](E(j));assert k not in values
        values[k]=(E(0),)*5
    assert len(values)==Q
    root=T["primitive_axis"](E)
    axis=T["powers"](root,AXIS)
    assert len(axis)==AXIS and len({V["key"](x) for x in axis})==AXIS and axis[-1]*root==1
    a=[values[V["key"](x)] for x in axis]
    X=R.gen()
    output=[]
    for i,name in enumerate(NAMES):
        w=[y[i] for y in a]
        p=T["inverse_bluestein"](R,w,1/root)
        q=[-v for v in T["mixed_dft"](w,1/root)]
        assert len(p)==AXIS and p==q and p[0]==0 and all(v**P==v for v in p)
        assert all(v==0 for v in p[LIMITS[i]+P+1:])
        H=R(p)
        assert H.degree()<=LIMITS[i]+P and all(H(E(j))==0 for j in range(P))
        B,rem=divmod(H,X**P-X)
        assert rem.is_zero() and B.degree()<=LIMITS[i] and H==(X**P-X)*B
        # All nonprime points follow from the 2280 independently
        # enumerated representative comparisons and ground-field descent.
        assert all(B(I["params"][idx])==full[idx][i] for idx in I["ids"])
        coeff=[]
        for j in range(B.degree()+1):
            x=B[j]; key=V["key"](x)
            z=key[0] if key else 0
            assert x==E(z)
            coeff.append(z)
        output.append({"name":name,"degree":B.degree(),"coefficients":coeff})
    print("weighted bank "+jtext({"evaluation_manifest_sha256":I["manifest"],"reconstruction_manifest_sha256":I["reconstruction_manifest"],
          "dual_ledger_sha256":ledger,
          "cubic_representatives":2280,"grid_size":Q,"weights":NAMES,"degrees":[r["degree"] for r in output],
          "coefficient_sha256":[hashrows(r["coefficients"]) for r in output],
          "bank_sha256":hashrows(output)}))
    for r in output:
        print("polynomial "+jtext(r),flush=True)
    print("All five dual transforms and pointwise coefficient re-evaluations passed.")
    print("No CRT, unit inverse, projective K screen or residue exclusion performed.")


if __name__=="__main__":
    assert len(argv)==2
    I=load_evaluation_inputs()
    interpolate(I,Path(argv[1]).resolve())
