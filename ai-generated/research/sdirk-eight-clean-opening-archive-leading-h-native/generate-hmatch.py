"""Join exactly the accepted literal H capsules via the checked append lemma."""
from hashlib import sha256
from pathlib import Path
import argparse

NS="RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection"
STEM="SDIRK8CleanOpeningArchiveLeadingH"
COVER_SHA="1b0d209a667620b2ffd0333b52871c4d9af0b99b009ae8f0a369217927cc40b5"

def generate(coverage:Path):
    data=coverage.read_bytes()
    assert sha256(data).hexdigest()==COVER_SHA
    groups={}
    for line in data.decode().splitlines():
        lo,n,stem=line.split()
        groups.setdefault(stem,[]).append((int(lo),int(n)))
    modules=[STEM+"Pilot",STEM+"Chunk008"]+[STEM+f"Chunk{x:03d}" for x in range(40,553,32)]
    assert list(groups)==modules
    expected=list(range(578))
    assert [k for stem in modules for lo,n in groups[stem] for k in range(lo,lo+n)]==expected
    out=["module\n",""]
    out += ["public import RKCert.ReviewedNative."+stem for stem in modules]
    out += ["","@[expose] public section","","/-! The checked exact capsules cover all 578 diagonal residues.",
            "Join only their bounded range proofs. The fixed-section H polynomial",
            "identity follows from the already proved degree bounds and injective",
            "grid theorem. No residue-extension transfer or valuation conclusion",
            "is made here. -/",f"namespace {NS}","open Polynomial",""]
    blocks=[]
    # Use explicitly typed small block joins to avoid reducing the large
    # Boolean predicate or elaborating one deeply nested term.
    for stem in modules:
        chunks=groups[stem]
        start=chunks[0][0]; end=chunks[-1][0]+chunks[-1][1]
        assert end-start==sum(n for _,n in chunks)
        name=f"h_block_{start:03d}"
        blocks.append((start,end-start,name))
        out.append(f"private theorem {name} : hChunk {start} {end-start}=true := by")
        length=chunks[0][1]; prev=f"h_chunk_{start:03d}"
        for k,(lo,n) in enumerate(chunks[1:],1):
            assert lo==start+length
            val=f"h_chunk_append (lo:={start}) (m:={length}) (n:={n}) {prev} h_chunk_{lo:03d}"
            length+=n
            if k==len(chunks)-1: out.append("  exact "+val)
            else:
                prev=f"h{k}"
                out.append(f"  have {prev} : hChunk {start} {length}=true :=\n    {val}")
        out.append("")
    out.append("theorem h_full_grid : hChunk 0 578=true := by")
    length=blocks[0][1]; prev=blocks[0][2]
    for k,(lo,n,name) in enumerate(blocks[1:],1):
        assert lo==length
        val=f"h_chunk_append (lo:=0) (m:={length}) (n:={n}) {prev} {name}"
        length+=n
        if k==len(blocks)-1: out.append("  exact "+val)
        else:
            prev=f"h{length:03d}"
            out.append(f"  have {prev} : hChunk 0 {length}=true :=\n    {val}")
    out += ["","/-- Actual fixed U=559 diagonal-leading omitted-row polynomial,",
            "not merely a coprime pair of independently supplied receipts. -/",
            "theorem leading_h_eq_receipt :",
            "    leadingArchiveRawI3 (X:(ZMod 1031)[X]) (C (559:ZMod 1031))=receiptHPoly :=",
            "  leading_h_eq_receipt_of_grid h_full_grid","",f"end {NS}",""]
    return "\n".join(out)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--coverage",required=True,type=Path)
    a=p.parse_args()
    print(generate(a.coverage),end="")
