"""Replay the unmodified Q seal using its historical Git source resolver.

The original source/replay manifest stays unchanged and is still
checked by the original runner. This launcher only replaces the
in-memory read of the pinned canonical sources, which have since
been consolidated independently in the shared working tree.
"""
from hashlib import sha256
from pathlib import Path

packet=Path(__file__).resolve().parent.parent/"clean-opening-archive-leading-q-audited-delta"
runner=packet/"replay.py"
raw=runner.read_bytes()
assert sha256(raw).hexdigest()=="758899554299076dff2557dea38efb0d351dbd2e865a501c75fed033c9fc34db"
old='        b = ((repo if rel.startswith("RKResearch/") or rel=="RKResearch.lean" else base)/rel).read_bytes()'
new='        b = subprocess.check_output(["git","-C",str(repo),"cat-file","blob",tree[rel]])'
site=b'    exec(compile(src,str(diag["ENGINE"]),"exec"),engine)'
assert raw.count(site)==1
insert=(f"    assert src.count({old.encode()!r})==1\n"
        f"    src=src.replace({old.encode()!r},{new.encode()!r})\n").encode()
data=raw.replace(site,insert+site)
env={"__name__":"__main__","__file__":str(runner)}
exec(compile(data,str(runner),"exec"),env)
