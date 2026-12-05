"""Replay the complete actual fixed-section H identity and audit from the Q and LH inputs."""
import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import subprocess

P=Path(__file__).resolve().parent
REL=Path("RKCert/ReviewedNative")
STEM="SDIRK8CleanOpeningArchiveLeadingH"
SUFFIXES=(".olean",".olean.private",".olean.server",".ir",".ir.sig")
ENGINE=Path("ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py")
ENGINE_SHA="e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
STOCK={"Tactic/NormNum/Prime.olean":"da110590e8e3a9a729053e1e17601901a7a180eb5782360ae88dafc54afcf814"}

def digest(b): return sha256(b).hexdigest()
def file_hash(p): return digest(p.read_bytes())
def rows(p): return {name:pin for pin,name in (ln.split() for ln in p.read_text().splitlines())}
def aggregate(hashes):
    return digest("".join(f"{pin}  {name}\n" for name,pin in sorted(hashes.items())).encode())

def check_manifest(base, pin=None):
    f=base/"SHA256SUMS"
    if pin is not None: assert file_hash(f)==pin,base
    tab=rows(f)
    for name,want in tab.items():
        assert file_hash((base/name).resolve())==want,(base,name)
    return tab

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("repo","q-packet","lh-packet","q-ancestor","lh-ancestor","lean","library-root"):
        parser.add_argument("--"+name,required=True,type=Path)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--verify-only",action="store_true")
    args=parser.parse_args()
    check_manifest(P)
    lock=json.loads((P/"ANCESTOR-LOCK.json").read_text())
    check_manifest(args.q_packet,lock["q_packet_sha256"])
    check_manifest(args.lh_packet,lock["lh_packet_sha256"])
    assert file_hash(args.lean)==lock["lean_executable_sha256"]
    for f,pin in STOCK.items():
        assert file_hash(args.library_root/"mathlib/.lake/build/lib/lean/Mathlib"/f)==pin,f
    # The independently replayed Q overlay includes seven proof
    # families and their ancestors. Omit only the Q audit family.
    exclude={str(REL/("SDIRK8CleanOpeningArchiveLeadingQAudit"+ext)) for ext in SUFFIXES}
    sources=[]
    artifacts={}
    q=args.q_ancestor.resolve()
    for pkg in ("RKCert","RKResearch"):
        for f in (q/pkg).rglob("*"):
            if f.is_file() and f.name.endswith(SUFFIXES):
                k=str(f.relative_to(q))
                if k not in exclude:
                    assert k not in artifacts
                    artifacts[k]=f.resolve(strict=True)
    actual={k:file_hash(p) for k,p in artifacts.items()}
    assert len(actual)==lock["q_proof_objects"]
    assert aggregate(actual)==lock["q_proof_object_sha256"]
    lh=args.lh_ancestor.resolve()
    for stem in ("IntegerChunkedBezout","SDIRK8CleanOpeningArchiveLeadingLHData"):
        for ext in SUFFIXES:
            rel=REL/(stem+ext); k=str(rel)
            f=(lh/rel).resolve(strict=True)
            assert k not in artifacts and f.is_file(),k
            artifacts[k]=f
    actual={k:file_hash(p) for k,p in artifacts.items()}
    assert len(actual)==lock["ancestor_object_files"]
    assert aggregate(actual)==lock["ancestor_object_sha256"]
    # Deterministic numeric source regeneration and no missed point.
    spec=importlib.util.spec_from_file_location("chunk_generator",P/"generate-hchunks.py")
    gen=importlib.util.module_from_spec(spec);spec.loader.exec_module(gen)
    cover=[]
    for name,pin in rows(P/"COMPILE-ORDER").items():
        f=(P/name).resolve()
        assert f.parent in {P/"lean",(P/"../../lean"/REL).resolve()} and file_hash(f)==pin
        sources.append(f)
        if f.stem.startswith(STEM+"Chunk"):
            start=int(f.stem.removeprefix(STEM+"Chunk"))
            assert f.read_text()==gen.generate(start,min(32,578-start))
        for a,b,n in re.findall(r"theorem h_chunk_(\d{3}) : hChunk (\d+) (\d+)=true := by decide",f.read_text()):
            assert int(a)==int(b) and 1<=int(n)<=4
            cover.append((int(b),int(n),f.stem))
    assert [p.stem for p in sources]==[STEM+"Grid",STEM+"Pilot",STEM+"Chunk008"]+[STEM+f"Chunk{x:03d}" for x in range(40,553,32)]+[STEM+"Match",STEM+"MatchAudit"]
    spec=importlib.util.spec_from_file_location("collector_generator",P/"generate-hmatch.py")
    gen=importlib.util.module_from_spec(spec);spec.loader.exec_module(gen)
    assert sources[-2].read_text()==gen.generate(P/"COVERAGE")
    assert len(cover)==145
    assert [k for lo,n,_ in sorted(cover) for k in range(lo,lo+n)]==list(range(578))
    assert (P/"COVERAGE").read_text()=="".join(f"{lo:03d} {n} {stem}\n" for lo,n,stem in sorted(cover))
    expected=rows(P/"REBUILT-ARTIFACTS")
    assert len(expected)==110 and not (actual.keys() & expected.keys())
    assert aggregate(actual|expected)==lock["result_object_sha256"]
    print("PASS: packet/source pins; exact 10490 object ingress; 22 leaves / 145 disjoint capsules / 578 points / collector regenerated",flush=True)
    if args.verify_only:
        assert args.output is None
        return
    assert args.output is not None and not args.output.exists()
    # Reuse the stock public serial checker, no unpinned options.
    src=subprocess.check_output(["git","-C",str(args.repo),"show",f"{lock['public_parent']}:{ENGINE}"])
    assert digest(src)==ENGINE_SHA
    engine={"__name__":"_pinned_replay_engine","__file__":__file__}
    exec(compile(src,str(ENGINE),"exec"),engine)
    def report(*a,**kw):
        if a!=("PASS: four fresh modules and both exact standard-only audits",): print(*a,**kw)
    engine["print"]=report
    libs=sorted(args.library_root.resolve().glob("*/.lake/build/lib/lean"))
    assert len(libs)>=8
    engine["build"](args.lean.resolve(),args.output.resolve(),libs,artifacts,sources)
    for rel,pin in expected.items():
        assert file_hash(args.output/rel)==pin,rel
    assert (args.output/(STEM+"MatchAudit.log")).read_bytes()==(P/"AXIOMS.out").read_bytes()
    print("PASS: 22 fresh sources, all 110 exact outputs, 578-point actual H identity, exact five-name standard-only audit.")

if __name__=="__main__": main()
