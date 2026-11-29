"""Independently replay all high-precision tableaux with the leaf-graft catalogue."""
import importlib.util
import json
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "leaf", HERE.parent/"dirk11-thirteen-split-prime-powers"/"verify.py")
leaf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(leaf)

def main():
    names = sorted((HERE/"literals").glob("*.json"))
    assert len(names)==11
    seen = set()
    for path in names:
        t = json.loads(path.read_text())
        p,e,m,A,b,c = (t[k] for k in ("prime","exponent","characteristic","A","b","c"))
        assert m==p**e and e==256 and p in leaf.LIMITS and t["stages"]==13 and t["order"]==11
        tied = p!=331 or "tied" in path.stem
        assert (p,tied) not in seen
        seen.add((p,tied))
        assert (c[1]==c[4])==tied
        actual,bush,tall = leaf.verify(A,b,m)
        assert actual==c and gcd(tall,m)==1
        print(f"{path.name}: 3047 rooted conditions, ordinary DIRK, "
              f"tall defect {tall%p} mod {p} (unit); tied clocks={tied}")

if __name__ == "__main__":
    main()
