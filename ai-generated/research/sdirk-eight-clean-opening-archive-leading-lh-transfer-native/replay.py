"""Replay the final actual L/H noncommon-root transfer, using the pinned prior packets."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

P=Path(__file__).resolve().parent
REL=Path("RKCert/ReviewedNative")
STEM="SDIRK8CleanOpeningArchiveLeadingLHTransfer"
SUFFIXES=(".olean",".olean.private",".olean.server",".ir",".ir.sig")
ENGINE=Path("ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py")
ENGINE_SHA="e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"

def digest(b): return sha256(b).hexdigest()
def file_hash(p): return digest(p.read_bytes())
def rows(p): return {name:pin for pin,name in (ln.split() for ln in p.read_text().splitlines())}
def aggregate(d):
    return digest("".join(f"{pin}  {name}\n" for name,pin in sorted(d.items())).encode())

def check_manifest(base,pin=None):
    f=base/"SHA256SUMS"
    if pin is not None: assert file_hash(f)==pin,base
    for rel,want in rows(f).items():
        assert file_hash((base/rel).resolve())==want,(base,rel)

def tree(root,excluded=()):
    root=root.resolve()
    skip={str(REL/(stem+ext)) for stem in excluded for ext in SUFFIXES}
    out={}
    for pkg in ("RKCert","RKResearch"):
        for f in (root/pkg).rglob("*"):
            if f.is_file() and f.name.endswith(SUFFIXES):
                k=str(f.relative_to(root))
                if k not in skip: out[k]=f.resolve(strict=True)
    return out

def family(root,stem):
    return {str(REL/(stem+ext)):(root/REL/(stem+ext)).resolve(strict=True) for ext in SUFFIXES}

def fingerprint(artifacts):
    return {k:file_hash(p) for k,p in artifacts.items()}

def union(*parts):
    out={}
    for d in parts:
        for k,p in d.items():
            if k in out: assert file_hash(out[k])==file_hash(p),k
            else: out[k]=p
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for opt in ("repo","h-packet","l-packet","lh-packet","q-ancestor","h-ancestor","l-ancestor","lh-ancestor","lean","library-root"):
        p.add_argument("--"+opt,required=True,type=Path)
    p.add_argument("--output",type=Path)
    p.add_argument("--verify-only",action="store_true")
    a=p.parse_args()
    check_manifest(P)
    lock=json.loads((P/"ANCESTOR-LOCK.json").read_text())
    for packet,key in ((a.h_packet,"h_packet_sha256"),(a.l_packet,"l_packet_sha256"),(a.lh_packet,"lh_packet_sha256")):
        check_manifest(packet,lock[key])
    assert file_hash(a.lean)==lock["lean_executable_sha256"]
    hlock=json.loads((a.h_packet/"ANCESTOR-LOCK.json").read_text())
    assert hlock["lh_packet_sha256"]==lock["lh_packet_sha256"]
    # Reconstruct H's exact result closure from its verified Q ancestry,
    # the two inputs from LH, and its own 110 exact output artifacts.
    q=tree(a.q_ancestor,("SDIRK8CleanOpeningArchiveLeadingQAudit",))
    qs=fingerprint(q)
    assert len(qs)==hlock["q_proof_objects"] and aggregate(qs)==hlock["q_proof_object_sha256"]
    w=family(a.lh_ancestor,"IntegerChunkedBezout")|family(a.lh_ancestor,"SDIRK8CleanOpeningArchiveLeadingLHData")
    hs={k:(a.h_ancestor/k).resolve(strict=True) for k in rows(a.h_packet/"REBUILT-ARTIFACTS")}
    assert fingerprint(hs)==rows(a.h_packet/"REBUILT-ARTIFACTS")
    h_input=union(q,w)
    h_hash=fingerprint(h_input)
    assert len(h_hash)==hlock["ancestor_object_files"] and aggregate(h_hash)==hlock["ancestor_object_sha256"]
    h_full=union(h_input,hs)
    h_hash=fingerprint(h_full)
    assert len(h_hash)==lock["h_object_count"] and aggregate(h_hash)==lock["h_object_sha256"]
    l=tree(a.l_ancestor,("SDIRK8CleanOpeningArchiveLeadingClockAudit",))
    lh=fingerprint(l)
    assert len(lh)==lock["l_proof_object_count"] and aggregate(lh)==lock["l_proof_object_sha256"]
    b=union(w,family(a.lh_ancestor,"SDIRK8CleanOpeningArchiveLeadingLHBezoutData"),
        family(a.lh_ancestor,"SDIRK8CleanOpeningArchiveLeadingLHBezout"))
    bh=fingerprint(b)
    assert len(bh)==lock["lh_selected_object_count"] and aggregate(bh)==lock["lh_selected_object_sha256"]
    artifacts=union(h_full,l,b)
    ans=fingerprint(artifacts)
    assert len(ans)==lock["actual_object_count"] and aggregate(ans)==lock["actual_object_sha256"]
    proof={k:v for k,v in ans.items() if not k.startswith(str(REL/"SDIRK8CleanOpeningArchiveLeadingHMatchAudit."))}
    assert len(proof)==lock["proof_object_count"] and aggregate(proof)==lock["proof_object_sha256"]
    sources=[]
    for name,pin in rows(P/"COMPILE-ORDER").items():
        f=(P/name).resolve()
        assert f.parent in {P/"lean",(P/"../../lean"/REL).resolve()} and file_hash(f)==pin
        sources.append(f)
    assert [s.stem for s in sources]==[STEM,STEM+"Audit"]
    print("PASS: byte-pinned H, L and LH parent packets; exact overlapping union",len(ans),aggregate(ans),flush=True)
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
    env["build"](a.lean.resolve(),a.output.resolve(),libs,artifacts,sources)
    for path,pin in rows(P/"REBUILT-ARTIFACTS").items():
        assert file_hash(a.output/path)==pin,path
    assert (a.output/(STEM+"Audit.log")).read_bytes()==(P/"AXIOMS.out").read_bytes()
    print("PASS: actual L/H leading coefficients cannot vanish together, exact two fresh modules and three standard-only declarations")

if __name__=="__main__": main()
