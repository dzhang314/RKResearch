"""Historical replay of the completely checked actual leading clock receipt."""
import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile

P=Path(__file__).resolve().parent
PARENT="829520b596858d8c833821510a765a829fb55c59"
HELPER_SHA="57ec481d468e07e87ea74b48d7721f282f90f3ed658906c0cfc0e2ee21ae8b52"
BALANCED=Path("ai-generated/research/sdirk-eight-clean-opening-archive-balanced-leading-native")
BALANCED_SHA="1425b10c7b029d3a53c354a97ad6af179e10678d3766b51bf8c2d57e3b9b4385"
LH_SHA="7c1f34c67666fee61989ab3defbc53d69fb34f9699f5eb533c4671aa832bae49"
REL=Path("RKCert/ReviewedNative")
STOCK={
    "Data/List/GetD.olean":"a06912cf5a0177a58af0e9bba164cccfef0bc66a1ea76d7afe743fa3f09a2d60",
    "Algebra/Ring/Int/Defs.olean":"6cd51a8fb7f11992f5641c3cce0932c8197931083dd25e5445828fe9b6e88290",
}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def pairs(data):
    return {name:pin for pin,name in (row.split() for row in data.decode().splitlines())}

def main():
    parser=argparse.ArgumentParser(add_help=False)
    parser.add_argument("--repo",type=Path,required=True)
    parser.add_argument("--library-root",type=Path,required=True)
    args,_=parser.parse_known_args()
    repo=args.repo.resolve()
    git=["git","-C",str(repo)]
    def read(path):
        return subprocess.check_output([*git,"show",f"{PARENT}:{path}"])
    helper=P/"historical-prepare.py"
    assert digest(helper.read_bytes())==HELPER_SHA
    spec=importlib.util.spec_from_file_location("_pinned_historical_engine",helper)
    hist=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(hist)
    engine=hist.historical_engine(repo,PARENT)
    for f,pin in STOCK.items():
        assert engine["digest"](args.library_root/"mathlib/.lake/build/lib/lean/Mathlib"/f)==pin,f

    bidx=read(BALANCED/"SHA256SUMS")
    assert digest(bidx)==BALANCED_SHA
    bmap=pairs(bidx)
    def bchecked(rel):
        raw=read(BALANCED/rel)
        assert digest(raw)==bmap[rel],rel
        return raw
    bstem="PolynomialFixedCapRead"
    bsrc=bchecked("lean/"+bstem+".lean")
    bobj=(REL/bstem).with_suffix(".olean")
    bpin=pairs(bchecked("REBUILT-OLEANS"))[str(bobj)]
    assert bpin=="d54d4327d67f2b8c474be7cbd1a265e32accd6ebc8f6cb99f4c805edf43dce71"

    lp=Path(os.environ.get("LH_RECEIPT_PACKET",str(repo/"ai-generated/research/sdirk-eight-clean-opening-archive-leading-lh-bezout-native"))).resolve()
    lidx=(lp/"SHA256SUMS").read_bytes()
    assert digest(lidx)==LH_SHA
    lmap=pairs(lidx)
    def lchecked(rel):
        raw=(lp/rel).read_bytes()
        assert digest(raw)==lmap[rel],rel
        return raw
    lstem="SDIRK8CleanOpeningArchiveLeadingLHData"
    lrel="lean/"+lstem+".lean"
    ldata=lchecked(lrel)
    lobj=(REL/lstem).with_suffix(".olean")
    lpin=pairs(lchecked("REBUILT-OLEANS"))[str(lobj)]
    assert lpin=="eb080897c2d148a6016fd78412b76f95495812bc557c36656a6e1f7c062e290e"

    # Only these two small already-pinned source leaves are materialized;
    # the 2098 canonical ancestor sources are read directly from Git.
    with tempfile.TemporaryDirectory(prefix="rk-historical-clock-sources-") as temp:
        temp=Path(temp)
        bsource=temp/(bstem+".lean")
        lsource=temp/(lstem+".lean")
        bsource.write_bytes(bsrc);lsource.write_bytes(ldata)
        def load_rows():
            paths=[]
            for name,want in pairs((P/"COMPILE-ORDER").read_bytes()).items():
                f=(P/name).resolve()
                assert f.parent in {P/"lean",(P/"../../lean/RKCert/ReviewedNative").resolve()}
                assert engine["digest"](f)==want,f
                paths.append(f)
            assert [f.stem for f in paths]==["SDIRK8CleanOpeningArchiveLeadingClock",
                "IntegerHornerCoefficientMod","SDIRK8CleanOpeningArchiveLeadingClockMatch",
                "SDIRK8CleanOpeningArchiveLeadingClockAudit"]
            return paths
        prepare0=engine["prepare"]
        def prepare(repo,overlays,sources):
            stamp,a=prepare0(repo,overlays,[bsource,lsource,*sources])
            for stem,obj,pin in ((bstem,bobj,bpin),(lstem,lobj,lpin)):
                b=next(b for b in overlays if (b/obj).is_file())
                assert engine["digest"](b/obj)==pin,obj
                for ext in engine["ARTIFACT_SUFFIXES"]:
                    path=(REL/stem).with_suffix(ext)
                    assert str(path) not in a and (b/path).is_file(),path
                    a[str(path)]=(b/path).resolve()
            stamp["ancestor_object_files"]=len(a)
            stamp["ancestor_object_sha256"]=engine["aggregate"]({n:engine["digest"](p) for n,p in a.items()})
            stamp["published_balanced_packet_sha256"]=BALANCED_SHA
            stamp["lh_receipt_packet_sha256"]=LH_SHA
            return stamp,a
        build0=engine["build"]
        def build(*args):
            build0(*args)
            for name,want in pairs((P/"REBUILT-OLEANS").read_bytes()).items():
                assert engine["digest"](args[1]/name)==want,name
            assert (args[1]/"SDIRK8CleanOpeningArchiveLeadingClockAudit.log").read_bytes()==(P/"AXIOMS.out").read_bytes()
            print("PASS: actual opposite-leading clock equality, exact eight-declaration audit")
        def report(*args,**kw):
            if args!=("PASS: four fresh modules and both exact standard-only audits",):
                print(*args,**kw)
        engine.update(load_rows=load_rows,prepare=prepare,build=build,print=report,__doc__=__doc__)
        engine["main"]()

if __name__=="__main__":
    main()
