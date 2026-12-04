"""Freshly rebuild the single rear API change, its descendants, and the exact audit."""
import argparse
import hashlib
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

P = Path(__file__).resolve().parent
PARENT = "264d8c0648b3c92cc0be7c47b704e3f1f25dc0f1"
BASE = "ai-generated/research/sdirk-eight-clean-opening-archive-"
ENGINE = BASE + "scalar-normalization-native/replay.py"
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
STOCK = BASE + "constant-columns-native/DIRECT-IMPORTS"
STOCK_SHA = "e9e7fdc0d395255ecbd7d9f389ed494d243a341ac0aa813dc90272b8827fb545"
OLD_Q0_SHA = "9661df3422664ceb57495c93a15b5033c4dacafb966dcf9be2f5e04ebf59d527"

def apply_api(data, rel):
    """Apply the one additive hunk, without invoking Git against any worktree."""
    assert hashlib.sha256(data).hexdigest() == OLD_Q0_SHA
    left, right, hunk, *body = (P/"Q0Factor.public-api.patch").read_bytes().splitlines(keepends=True)
    assert left == f"--- a/{rel}\n".encode() and right == f"+++ b/{rel}\n".encode()
    assert hunk.startswith(b"@@ ") and all(b[:1] in (b" ", b"+") for b in body)
    old = b"".join(b[1:] for b in body if b.startswith(b" "))
    new = b"".join(b[1:] for b in body)
    assert old and data.count(old) == 1 and new != old
    return data.replace(old, new, 1)

def main():
    p = argparse.ArgumentParser(add_help=False)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--library-root", type=Path)
    a, _ = p.parse_known_args()
    repo = a.repo.resolve()
    libs = (a.library_root or repo/".lake/packages").resolve()

    def blob(name):
        return subprocess.check_output(["git","-C",str(repo),"show",f"{PARENT}:{name}"])

    engine_source = blob(ENGINE)
    stock = blob(STOCK)
    assert hashlib.sha256(engine_source).hexdigest() == ENGINE_SHA
    assert hashlib.sha256(stock).hexdigest() == STOCK_SHA
    e = {"__name__":"_pinned_ancestor_engine","__file__":__file__}
    exec(compile(engine_source,ENGINE,"exec"),e)
    e["COMMIT"] = PARENT
    direct_stock = [r.split()[1:] for r in stock.decode().splitlines() if r.startswith("library ")]
    direct_stock += [r.split() for r in (P/"STOCK-DELTA").read_text().splitlines()]
    for want, rel in direct_stock:
        assert e["digest"](libs/rel) == want, rel

    baseline_build = e["build"]

    def build(*args):
        baseline_build(*args)
        out = args[1]
        for row in (P/"REBUILT-OLEANS").read_text().splitlines():
            want, rel = row.split()
            assert e["digest"](out/rel) == want, rel
        print("PASS: seven exact fresh Lean objects and three standard-only declarations")

    def report(*args,**kw):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args,**kw)

    with TemporaryDirectory(prefix="archive-rear-sources-") as tmp:
        stage = Path(tmp)

        def load_rows():
            rows = []
            modes = []
            for line in (P/"SOURCE-ORDER").read_text().splitlines():
                want,mode,rel = line.split()
                if mode in {"api","parent"}:
                    f = Path(rel)
                    assert f.parent == Path("ai-generated/lean/RKCert/ReviewedNative"), f
                    data = blob(rel)
                    if mode == "api":
                        data = apply_api(data,rel)
                    source = stage/f.name
                    source.write_bytes(data)
                else:
                    assert mode == "local"
                    source = (P/rel).resolve()
                    assert source.parent in {P/"lean", (P/"../../lean/RKCert/ReviewedNative").resolve()}, source
                assert e["digest"](source) == want, source
                modes.append(mode)
                rows.append(source)
            assert modes == ["api","parent","parent","parent","parent","local","local"]
            assert len({r.name for r in rows}) == 7
            return rows

        e.update(load_rows=load_rows,build=build,print=report,__doc__=__doc__)
        e["main"]()

if __name__ == "__main__":
    main()
