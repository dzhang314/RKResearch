"""Replay only the verified LH receipt and three-name standard-axiom audit."""
import argparse
import hashlib
from pathlib import Path
import subprocess

P=Path(__file__).resolve().parent
PARENT="829520b596858d8c833821510a765a829fb55c59"
ENGINE=Path("ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py")
ENGINE_SHA="e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
STEM="SDIRK8CleanOpeningArchiveLeadingLH"
STOCK="af53e63c2b1c60a3d74e266d0bdac52ddf45f886391baac7a54ed3ec92914f70"

def pairs(data):
    return {name:pin for pin,name in (row.split() for row in data.decode().splitlines())}

def main():
    parser=argparse.ArgumentParser(add_help=False)
    parser.add_argument("--repo",type=Path,required=True)
    parser.add_argument("--library-root",type=Path,required=True)
    args,_=parser.parse_known_args()
    repo=args.repo.resolve()
    src=subprocess.check_output(["git","-C",str(repo),"show",f"{PARENT}:{ENGINE}"])
    assert hashlib.sha256(src).hexdigest()==ENGINE_SHA
    engine={"__name__":"_pinned_ancestor_engine","__file__":__file__}
    exec(compile(src,str(ENGINE),"exec"),engine)
    engine["COMMIT"]=PARENT
    stock=args.library_root/"mathlib/.lake/build/lib/lean/Mathlib/Algebra/GroupWithZero/NeZero.olean"
    assert engine["digest"](stock)==STOCK
    def load_rows():
        paths=[]
        for name,want in pairs((P/"COMPILE-ORDER").read_bytes()).items():
            f=(P/name).resolve()
            assert f.parent in {P/"lean",(P/"../../lean/RKCert/ReviewedNative").resolve()}
            assert engine["digest"](f)==want,f
            paths.append(f)
        assert [f.stem for f in paths]==[STEM+s for s in ("Data","BezoutData","Bezout","BezoutAudit")]
        for name,f in zip(("generate.py","generate-bezout.py"),paths):
            generated=subprocess.check_output(["python3","-B",str(P/name),"--repo",str(repo)])
            assert generated==f.read_bytes(),name
        return paths
    build0=engine["build"]
    def build(*args):
        build0(*args)
        for name,want in pairs((P/"REBUILT-OLEANS").read_bytes()).items():
            assert engine["digest"](args[1]/name)==want,name
        assert (args[1]/(STEM+"BezoutAudit.log")).read_bytes()==(P/"AXIOMS.out").read_bytes()
        print("PASS: actual native LH receipt Bezout identity and exact three-name audit; receipt only")
    def report(*args,**kw):
        if args!=("PASS: four fresh modules and both exact standard-only audits",):
            print(*args,**kw)
    engine.update(load_rows=load_rows,build=build,print=report,__doc__=__doc__)
    engine["main"]()

if __name__=="__main__":
    main()
