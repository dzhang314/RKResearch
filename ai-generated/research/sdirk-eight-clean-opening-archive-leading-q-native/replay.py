"""Replay the fixed diagonal raw-cofactor interpolation, using a pinned ancestor runner."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

P = Path(__file__).resolve().parent
PARENT = "829520b596858d8c833821510a765a829fb55c59"
DIA = Path("ai-generated/research/sdirk-eight-clean-opening-archive-leading-diagonal-degree-native")
DIA_MANIFEST = "69cb50e03bfd7dea642b521e64b42f4ccf8fca6e83309c94d49c87a73f6e970e"
DIA_RUNNER = "080c344dad1f2fdf03e67c508fdd349fd281c31d6d5d89d993b7099737432d5a"
REL = Path("RKCert/ReviewedNative")
STEM = "SDIRK8CleanOpeningArchiveLeadingQ"
STOCK = {
    "Algebra/Field/ZMod.olean": "e3ae19fe0e7b0869b4d7ceff0250f53d93d89785686b5c5211829bfafb5009aa",
    "Algebra/Polynomial/Roots.olean": "c12119ad8a7170629cf74cd85f07b474979b97e16ae1e5708c01dd12a1dd2954",
    "Tactic/NormNum/Prime.olean": "da110590e8e3a9a729053e1e17601901a7a180eb5782360ae88dafc54afcf814",
    "Tactic/FinCases.olean": "1271d87647c93114aae7c6ba99e16248dd0b29a69cc90d0a5d541e183cbe513f",
}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def pairs(data):
    return {name: pin for pin, name in (row.split() for row in data.decode().splitlines())}

def main():
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--library-root", type=Path, required=True)
    args, _ = parser.parse_known_args()
    repo = args.repo.resolve()
    git = ["git", "-C", str(repo)]
    def read(path):
        return subprocess.check_output([*git,"show",f"{PARENT}:{path}"])
    index = read(DIA/"SHA256SUMS")
    assert digest(index)==DIA_MANIFEST
    dia_runner=read(DIA/"replay.py")
    assert digest(dia_runner)==DIA_RUNNER==pairs(index)["replay.py"]
    diag={"__name__":"_pinned_diagonal_runner","__file__":__file__}
    exec(compile(dia_runner,str(DIA/"replay.py"),"exec"),diag)
    src=read(diag["ENGINE"])
    assert digest(src)==diag["ENGINE_SHA"]
    engine={"__name__":"_pinned_ancestor_engine","__file__":__file__}
    exec(compile(src,str(diag["ENGINE"]),"exec"),engine)
    engine["COMMIT"]=PARENT
    for path,want in STOCK.items():
        assert engine["digest"](args.library_root/"mathlib/.lake/build/lib/lean/Mathlib"/path)==want,path
    previous=diag["PREVIOUS"]+tuple(
        (DIA.name,DIA_MANIFEST,"SDIRK8CleanOpeningArchiveLeadingDiagonal"+suffix,
         "published_diagonal_packet_sha256") for suffix in
         ("CalibrationDegree","DeckDegree","I3Degree"))
    upstream=[]
    for name,pin,stem,lock_key in previous:
        base=Path("ai-generated/research")/name
        index=read(base/"SHA256SUMS")
        assert digest(index)==pin,name
        manifest=pairs(index)
        def checked(rel):
            data=read(base/rel)
            assert digest(data)==manifest[rel],rel
            return data
        rel=f"lean/{stem}.lean"
        data=checked(rel)
        source=repo/base/rel
        if not source.is_file():
            source=repo/"ai-generated/lean"/REL/(stem+".lean")
        assert source.read_bytes()==data,source
        obj=(REL/stem).with_suffix(".olean")
        upstream.append((source,obj,pairs(checked("REBUILT-OLEANS"))[str(obj)],lock_key,pin))
    def load_rows():
        paths=[]
        for name,want in pairs((P/"COMPILE-ORDER").read_bytes()).items():
            f=(P/name).resolve()
            assert f.parent in {P/"lean",(P/"../../lean/RKCert/ReviewedNative").resolve()}
            assert engine["digest"](f)==want,f
            paths.append(f)
        assert [p.stem for p in paths]==[STEM+s for s in ("Map","Data","Grid","Pilot","Chunk004","Chunk020","Match","Audit")]
        generated=subprocess.check_output(["python3","-B",str(P/"generate.py"),"--repo",str(repo)])
        assert generated==paths[1].read_bytes(),"Q receipt regeneration"
        return paths
    prepare0=engine["prepare"]
    def prepare(repo,overlays,sources):
        stamp,a=prepare0(repo,overlays,[*(r[0] for r in upstream),*sources])
        for source,obj,pin,lock_key,packet in upstream:
            b=next(b for b in overlays if (b/obj).is_file())
            assert engine["digest"](b/obj)==pin,obj
            for ext in engine["ARTIFACT_SUFFIXES"]:
                path=(REL/source.stem).with_suffix(ext)
                assert str(path) not in a and (b/path).is_file(),path
                a[str(path)]=(b/path).resolve()
            stamp[lock_key]=packet
        stamp["ancestor_object_files"]=len(a)
        stamp["ancestor_object_sha256"]=engine["aggregate"]({n:engine["digest"](p) for n,p in a.items()})
        return stamp,a
    build0=engine["build"]
    def build(*args):
        build0(*args)
        for name,want in pairs((P/"REBUILT-OLEANS").read_bytes()).items():
            assert engine["digest"](args[1]/name)==want,name
        assert (args[1]/(STEM+"Audit.log")).read_bytes()==(P/"AXIOMS.out").read_bytes()
        print("PASS: eight fresh modules, actual 43-point cofactor identities, exact ten-name audit")
    def report(*args,**kw):
        if args!=("PASS: four fresh modules and both exact standard-only audits",):
            print(*args,**kw)
    engine.update(load_rows=load_rows,prepare=prepare,build=build,print=report,__doc__=__doc__)
    engine["main"]()

if __name__=="__main__":
    main()
