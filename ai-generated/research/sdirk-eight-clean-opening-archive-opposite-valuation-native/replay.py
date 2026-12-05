"""Replay conditional opposite-opening integrality, retaining diagonal membership."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

P=Path(__file__).resolve().parent
REL=Path("RKCert/ReviewedNative")
STEM="SDIRK8CleanOpeningArchiveOppositeValuation"
SUFFIXES=(".olean",".olean.private",".olean.server",".ir",".ir.sig")
ENGINE=Path("ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py")
ENGINE_SHA="e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"

def digest(b): return sha256(b).hexdigest()
def h(p): return digest(p.read_bytes())
def rows(p): return {name:pin for pin,name in (ln.split() for ln in p.read_text().splitlines())}
def agg(d): return digest("".join(f"{v}  {k}\n" for k,v in sorted(d.items())).encode())
def pins(d): return {k:h(p) for k,p in d.items()}
def manifest(p,want=None):
    f=p/"SHA256SUMS"
    if want is not None: assert h(f)==want,p
    for k,v in rows(f).items(): assert h((p/k).resolve())==v,(p,k)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for opt in ("repo","transfer-packet","unit-root-packet","transfer-ancestor","unit-root-ancestor","lean","library-root"):
        p.add_argument("--"+opt,required=True,type=Path)
    p.add_argument("--output",type=Path);p.add_argument("--verify-only",action="store_true")
    a=p.parse_args()
    manifest(P)
    lock=json.loads((P/"ANCESTOR-LOCK.json").read_text())
    manifest(a.transfer_packet,lock["transfer_packet_sha256"])
    manifest(a.unit_root_packet,lock["unit_root_packet_sha256"])
    assert h(a.lean)==lock["lean_executable_sha256"]
    for k,v in lock["stock"].items(): assert h(a.library_root/"mathlib/.lake/build/lib/lean/Mathlib"/k)==v,k
    # The fresh transfer output has exactly the previously verified
    # H/L/LH union and two transfer sources. Ignore only the new family
    # and this packet's outputs if a completed worker overlay is supplied.
    root=a.transfer_ancestor.resolve()
    skip={str(REL/(s+e)) for s in ("ValuationUnitRootIngress",STEM,STEM+"Audit") for e in SUFFIXES}
    ancestors={}
    for pkg in ("RKCert","RKResearch"):
        for f in (root/pkg).rglob("*"):
            if f.is_file() and f.name.endswith(SUFFIXES):
                k=str(f.relative_to(root))
                if k not in skip: ancestors[k]=f.resolve(strict=True)
    base=pins(ancestors)
    assert len(base)==lock["transfer_result_objects"] and agg(base)==lock["transfer_result_sha256"]
    for k,v in rows(a.transfer_packet/"REBUILT-ARTIFACTS").items(): assert base[k]==v,k
    unit={str(REL/("ValuationUnitRootIngress"+e)):(a.unit_root_ancestor/REL/("ValuationUnitRootIngress"+e)).resolve(strict=True) for e in SUFFIXES}
    u=pins(unit)
    assert len(u)==lock["unit_root_family_files"] and agg(u)==lock["unit_root_family_sha256"]
    assert u[str(REL/"ValuationUnitRootIngress.olean")]==lock["unit_root_object_sha256"]
    assert not (base.keys()&u.keys())
    full=base|u; ancestors.update(unit)
    assert len(full)==lock["actual_objects"] and agg(full)==lock["actual_sha256"]
    expected=rows(P/"REBUILT-ARTIFACTS")
    assert len(expected)==10 and not (expected.keys()&full.keys())
    assert len(full|expected)==lock["result_objects"] and agg(full|expected)==lock["result_sha256"]
    sources=[]
    for k,v in rows(P/"COMPILE-ORDER").items():
        f=(P/k).resolve(); assert f.parent in {P/"lean",(P/"../../lean"/REL).resolve()} and h(f)==v
        sources.append(f)
    assert [f.stem for f in sources]==[STEM,STEM+"Audit"]
    print("PASS: exact prior transfer and unit-root bytes; conditional proof ingress",len(full),agg(full),flush=True)
    if a.verify_only:
        assert a.output is None
        return
    assert a.output is not None and not a.output.exists()
    src=subprocess.check_output(["git","-C",str(a.repo),"show",f"{lock['public_parent']}:{ENGINE}"])
    assert digest(src)==ENGINE_SHA
    env={"__name__":"_pinned_replay_engine","__file__":__file__}
    exec(compile(src,str(ENGINE),"exec"),env)
    def report(*x,**kw):
        if x!=("PASS: four fresh modules and both exact standard-only audits",): print(*x,**kw)
    env["print"]=report
    libs=sorted(a.library_root.resolve().glob("*/.lake/build/lib/lean"));assert len(libs)>=8
    env["build"](a.lean.resolve(),a.output.resolve(),libs,ancestors,sources)
    for k,v in expected.items(): assert h(a.output/k)==v,k
    assert (a.output/(STEM+"Audit.log")).read_bytes()==(P/"AXIOMS.out").read_bytes()
    print("PASS: original opposite opening integral conditional on diagonal membership; exact two fresh modules and two-name standard-only audit")

if __name__=="__main__":main()
