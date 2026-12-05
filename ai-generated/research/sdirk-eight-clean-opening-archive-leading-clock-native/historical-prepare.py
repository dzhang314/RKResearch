"""Historical source verification without mutating a shared Git worktree.

The existing ancestor engine is still checked by its exact public digest.
Only the source-byte resolver changes: use the pinned tree's Git blob,
rather than requiring the current worktree to have that historical byte
sequence. The engine continues to verify Git blob IDs, source/lock SHA256,
and overlay source/artifact bytes. No compiler is invoked.
"""
from hashlib import sha256
from pathlib import Path
import subprocess

ENGINE=Path("ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py")
ENGINE_SHA="e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
OLD=b'        b = ((repo if rel.startswith("RKResearch/") or rel=="RKResearch.lean" else base)/rel).read_bytes()'
NEW=b'        b = subprocess.check_output(["git","-C",str(repo),"cat-file","blob",tree[rel]])'

def historical_engine(repo,commit):
    src=subprocess.check_output(["git","-C",str(repo),"show",f"{commit}:{ENGINE}"])
    assert sha256(src).hexdigest()==ENGINE_SHA
    assert src.count(OLD)==1
    source=src.replace(OLD,NEW)
    engine={"__name__":"_historical_ancestor_engine","__file__":__file__}
    exec(compile(source,str(ENGINE),"exec"),engine)
    engine["COMMIT"]=commit
    return engine
