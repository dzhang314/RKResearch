#!/usr/bin/env python3
"""Replay the fixed Lobatto sixth tests with the endpoint as sixth label."""
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
import runpy
import sys

BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-lobatto-one-exterior-complete"
CHECKS=(
    ("dirk14-width-twenty-low-fifteen-nineteen-eight-weight-lobatto-two-exterior-complete","variable-mask.diff"),
    ("dirk14-width-twenty-low-fifteen-nineteen-eight-weight-lobatto-complete","two-masks.diff"),
)

if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    here=Path(__file__).resolve().parent
    roots=[Path(r) for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
    def locate(d,f):
        return next(p for r in roots if (p:=r/d/f).exists())
    base=locate(BASE,"replay.py").read_bytes()
    for i,(d,diff) in enumerate(CHECKS):
        loader=runpy.run_path(str(locate(d,"replay.py")))
        assert sha256(base).hexdigest()==loader["BASE_SHA"]
        text=loader["apply_extension"](base,locate(d,diff).read_bytes())
        assert sha256(text).hexdigest()==loader["PATCHED_SHA"]
        text=text.decode()
        old='last=next(r for r in inside if r not in clocks)'
        assert text.count(old)==1
        text=text.replace(old,'last=1')
        if i==0:
            before="assert not g[4]\n                        eqs.append(g); leads.append(g[3])"
            after="eqs.append(g); leads.append(g[4])"
            assert text.count(before)==1
            text=text.replace(before,after)
        print(["Endpoint sixth: no or one completion.","Endpoint sixth: two completions."][i],flush=True)
        exec(compile(text,str(locate(d,diff)),"exec"),{"__name__":"__main__"})
