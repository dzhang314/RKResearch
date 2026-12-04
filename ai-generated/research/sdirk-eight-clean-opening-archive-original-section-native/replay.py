"""Rebuild the existing curve dependency and the three new physical-section sources."""
import argparse
import hashlib
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

P=Path(__file__).resolve().parent
PARENT="eba7e9127ad793ecb6f0842c272eb0b158bf40ba"
ENGINE="ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py"
ENGINE_SHA="e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"

def main():
    p=argparse.ArgumentParser(add_help=False)
    p.add_argument("--repo",type=Path,required=True)
    a,_=p.parse_known_args()
    repo=a.repo.resolve()

    def blob(name):
        return subprocess.check_output(["git","-C",str(repo),"show",f"{PARENT}:{name}"])

    code=blob(ENGINE)
    assert hashlib.sha256(code).hexdigest()==ENGINE_SHA
    e={"__name__":"_pinned_ancestor_engine","__file__":__file__}
    exec(compile(code,ENGINE,"exec"),e)
    e["COMMIT"]=PARENT
    compile_fresh=e["build"]

    def build(*args):
        compile_fresh(*args)
        out=args[1]
        for line in (P/"REBUILT-OLEANS").read_text().splitlines():
            pin,rel=line.split()
            assert e["digest"](out/rel)==pin,rel
        print("PASS: four exact fresh objects and the three-declaration standard-only audit")

    def report(*args,**kw):
        if args!=("PASS: four fresh modules and both exact standard-only audits",):
            print(*args,**kw)

    with TemporaryDirectory(prefix="archive-physical-section-source-") as tmp:
        stage=Path(tmp)

        def load_rows():
            result=[]
            modes=[]
            dirs={P/"lean",(P/"../../lean/RKCert/ReviewedNative").resolve()}
            for line in (P/"SOURCE-ORDER").read_text().splitlines():
                want,mode,rel=line.split()
                if mode=="parent":
                    f=Path(rel)
                    assert f.parent==Path("ai-generated/lean/RKCert/ReviewedNative"),f
                    source=stage/f.name
                    source.write_bytes(blob(rel))
                else:
                    assert mode=="local"
                    source=(P/rel).resolve()
                    assert source.parent in dirs,source
                assert e["digest"](source)==want,source
                result.append(source)
                modes.append(mode)
            assert modes==["parent","local","local","local"]
            assert len({r.name for r in result})==4
            return result

        e.update(load_rows=load_rows,build=build,print=report,__doc__=__doc__)
        e["main"]()

if __name__=="__main__":
    main()
