"""Rebuild fixed-cap word coefficient transfer and its exact audit."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess

P=Path(__file__).resolve().parent
PARENT="e1ef9ab9dd0580d9bd23e0c9175562c6a0e65f36"
ENGINE="ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py"
ENGINE_SHA="e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"


def main():
    p=argparse.ArgumentParser(add_help=False)
    p.add_argument("--repo",required=True,type=Path)
    p.add_argument("--library-root",required=True,type=Path)
    a,_=p.parse_known_args()
    raw=subprocess.check_output(["git","-C",str(a.repo),"show",f"{PARENT}:{ENGINE}"])
    assert sha256(raw).hexdigest()==ENGINE_SHA
    engine={"__name__":"_pinned_engine","__file__":__file__}
    exec(compile(raw,ENGINE,"exec"),engine)
    engine["COMMIT"]=PARENT
    assert engine["digest"](a.library_root/"mathlib/.lake/build/lib/lean/Mathlib/Algebra/Polynomial/Degree/Operations.olean")==(
        "5318586e256b42782f6df6696f01827a89713c8abfeee6ba23f213bbbb8ee019")
    def load_rows():
        dirs={P/"lean",(P/"../../lean/RKCert/ReviewedNative").resolve()}
        sources=[]
        for row in (P/"COMPILE-ORDER").read_text().splitlines():
            h,n=row.split()
            f=(P/n).resolve()
            assert f.parent in dirs and engine["digest"](f)==h,f
            sources.append(f)
        assert [f.stem for f in sources]==["IntegralWordLeadingCoeff","IntegralWordLeadingCoeffAudit"]
        return sources
    fresh=engine["build"]
    def build(*args):
        fresh(*args)
        for row in (P/"REBUILT-OLEANS").read_text().splitlines():
            h,n=row.split()
            assert engine["digest"](args[1]/n)==h,n
        assert (args[1]/"IntegralWordLeadingCoeffAudit.log").read_bytes()==(P/"AXIOMS.out").read_bytes()
        print("PASS: generic fixed-cap word coefficient and exact three-name audit")
    def report(*args,**kw):
        if args!=("PASS: four fresh modules and both exact standard-only audits",):
            print(*args,**kw)
    engine.update(load_rows=load_rows,build=build,print=report,__doc__=__doc__)
    engine["main"]()


if __name__=="__main__":
    main()
