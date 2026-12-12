#!/usr/bin/env python3
"""Cold explicit-comparison replay of the historic constant-multiplier packet."""
from hashlib import sha256
from pathlib import Path

directory = (
    Path(__file__).resolve().parent.parent
    / "erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-constant-complete"
)
historic = directory / "replay.py"
source = historic.read_bytes()
assert sha256(source).hexdigest() == "4539baf0210f082dc9d795f72d54d4d54c43eb8eecf5ab9d5b64ccf32744a46c"
fixes = {
    "assert P(p) and P(r) and p and r and p != r":
        "assert all(x != 0 for x in [P(p), P(r), p, r, p-r])",
    "assert t and A and dy":
        "assert all(x != 0 for x in [t, A, dy])",
    "assert all([p-2*u,u-t,u-p,t-p,P(t),P(u),r-t,r-u])":
        "assert all(x != 0 for x in [p-2*u,u-t,u-p,t-p,P(t),P(u),r-t,r-u])",
    "assert all(M(x) for x in [K(0),t,u,p,r,*map(K,roots)])":
        "assert all(M(x) != 0 for x in [K(0),t,u,p,r,*map(K,roots)])",
    "assert phi and r and r-p":
        "assert all(x != 0 for x in [phi, r, r-p])",
    "int(bool(z)) for z in out":
        "int(z != 0) for z in out",
}
replay = source.decode("utf-8")
for old, new in fixes.items():
    assert replay.count(old) == 1
    replay = replay.replace(old, new)
assert "bool(" not in replay
print("historical source pin verified; all six extension-field scalar checks made explicit")
exec(compile(replay, str(historic), "exec"),
     {"__name__": "__main__", "__file__": str(historic)})
