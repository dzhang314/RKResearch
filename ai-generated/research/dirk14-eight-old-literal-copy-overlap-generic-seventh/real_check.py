"""Specialization of the local generic controls at the actual joint ninth."""
import importlib.util
from pathlib import Path
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("actual_joint_nine",HERE.parent/"dirk14-eight-old-literal-copy-overlap-nine-scalar"/"replay.py")
j=importlib.util.module_from_spec(spec)
spec.loader.exec_module(j)

def main():
    s,data=j.certify()
    x=j.b(j.CENTER[0])+j.B(0,j.b(j.RAD).upper())
    th=j.D(x,[j.B(1),j.B(0),j.B(0)])
    w=(42-84*th)/(100*th*th-135*th+23)
    d=w*th
    assert w.d[0]>0
    assert 0 not in (200*d-135*w+84).v
    lc=j.rr(j.table[12].lc(),th)
    assert 0 not in lc.v
    print("Joint ninth: physical w derivative",w.d[0].str(12),
          "true sixth-diagonal derivative",(200*d-135*w+84).v.str(12),
          "nonzero seventh leading coefficient",lc.v.str(10))
    print("Open actual local controls (r,u,v8); no tenth or full order claim.")
if __name__=="__main__":
    main()
