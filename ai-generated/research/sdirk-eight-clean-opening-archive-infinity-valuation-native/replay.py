"""Replay unconditional opposite-opening membership, including the nonintegral-diagonal branch."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

P=Path(__file__).resolve().parent
REL=Path("RKCert/ReviewedNative")
STEM="SDIRK8CleanOpeningArchiveInfinity"
SUFFIXES=(".olean",".olean.private",".olean.server",".ir",".ir.sig")
MODULES=["IntegerCapReverseEval",STEM+"Clock",STEM+"Top",STEM+"Valuation",STEM+"ValuationAudit"]
ENGINE=Path("ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py")
ENGINE_SHA="e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"

def digest(b):return sha256(b).hexdigest()
def h(p):return digest(p.read_bytes())
def rows(p):return {name:pin for pin,name in (ln.split() for ln in p.read_text().splitlines())}
def agg(d):return digest("".join(f"{v}  {k}\n" for k,v in sorted(d.items())).encode())
def manifest(p,want=None):
    f=p/"SHA256SUMS"
    if want is not None:assert h(f)==want,p
    for k,v in rows(f).items():assert h((p/k).resolve())==v,(p,k)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for opt in ("repo","conditional-packet","conditional-ancestor","lean","library-root"):
        p.add_argument("--"+opt,required=True,type=Path)
    p.add_argument("--output",type=Path);p.add_argument("--verify-only",action="store_true")
    a=p.parse_args()
    manifest(P)
    lock=json.loads((P/"ANCESTOR-LOCK.json").read_text())
    manifest(a.conditional_packet,lock["conditional_packet_sha256"])
    assert h(a.lean)==lock["lean_executable_sha256"]
    for k,v in lock["stock"].items():assert h(a.library_root/"mathlib/.lake/build/lib/lean/Mathlib"/k)==v,k
    assert h(P/"verify-infinity-tensor.py")==lock["exact_python_sha256"]
    assert h(P/"INFINITY-TENSOR-CHECK.out")==lock["exact_receipt_sha256"]
    assert subprocess.check_output(["python3","-B",str(P/"verify-infinity-tensor.py"),"--repo",str(a.repo)])==(P/"INFINITY-TENSOR-CHECK.out").read_bytes()
    root=a.conditional_ancestor.resolve()
    # Exclude precisely this packet's modules if a completed overlay
    # is supplied; independent cold input does not contain them.
    skip={str(REL/(s+e)) for s in MODULES for e in SUFFIXES}
    ancestors={}
    for pkg in ("RKCert","RKResearch"):
        for f in (root/pkg).rglob("*"):
            if f.is_file() and f.name.endswith(SUFFIXES):
                k=str(f.relative_to(root))
                if k not in skip:ancestors[k]=f.resolve(strict=True)
    base={k:h(f) for k,f in ancestors.items()}
    assert len(base)==lock["ancestor_object_files"] and agg(base)==lock["ancestor_object_sha256"]
    for k,v in rows(a.conditional_packet/"REBUILT-ARTIFACTS").items():assert base[k]==v,k
    expected=rows(P/"REBUILT-ARTIFACTS")
    assert len(expected)==25 and not (base.keys()&expected.keys())
    assert len(base|expected)==lock["result_object_files"] and agg(base|expected)==lock["result_object_sha256"]
    sources=[]
    for k,v in rows(P/"COMPILE-ORDER").items():
        f=(P/k).resolve();assert f.parent in {P/"lean",(P/"../../lean"/REL).resolve()} and h(f)==v
        sources.append(f)
    assert [f.stem for f in sources]==MODULES
    print("PASS: exact conditional parent, normalized tensor receipt regenerated, proof ingress",len(base),agg(base),flush=True)
    if a.verify_only:
        assert a.output is None
        return
    assert a.output is not None and not a.output.exists()
    src=subprocess.check_output(["git","-C",str(a.repo),"show",f"{lock['public_parent']}:{ENGINE}"])
    assert digest(src)==ENGINE_SHA
    env={"__name__":"_pinned_replay_engine","__file__":__file__}
    exec(compile(src,str(ENGINE),"exec"),env)
    def report(*x,**kw):
        if x!=("PASS: four fresh modules and both exact standard-only audits",):print(*x,**kw)
    env["print"]=report
    libs=sorted(a.library_root.resolve().glob("*/.lake/build/lib/lean"));assert len(libs)>=8
    env["build"](a.lean.resolve(),a.output.resolve(),libs,ancestors,sources)
    for k,v in expected.items():assert h(a.output/k)==v,k
    assert (a.output/(STEM+"ValuationAudit.log")).read_bytes()==(P/"AXIOMS.out").read_bytes()
    print("PASS: five fresh sources, unconditional original opposite-opening membership at chosen place, exact nine-name standard-only audit")

if __name__=="__main__":main()
