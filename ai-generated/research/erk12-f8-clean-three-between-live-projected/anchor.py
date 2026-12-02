"""Outward six-variable derivative on the reposed exact first-two-reader root."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from flint import arb_mat,arb
from kernel import ndim6
from real6 import aQ,D,dQ,sqrt
from hashlib import sha256
import os,sys

base=Path(os.environ.get("RK_TWO_SHARED_PACKET",str(Path(__file__).resolve().parent.parent/"erk12-f8-clean-moving-two-shared-root")))
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="fd0b33f1f62b53799595373572cc9558bcb10a5e3db3ff51d281903dfe974562"
for row in (base/"MANIFEST.sha256").read_text().splitlines():
    d,name=row.split()
    assert sha256((base/name).read_bytes()).hexdigest()==d
old_kernel=spec_from_file_location("older_kernel",base/"kernel.py")
oldm=module_from_spec(old_kernel);old_kernel.loader.exec_module(oldm)
oldv=spec_from_file_location("older_box",base/"verify.py")
older=module_from_spec(oldv)
keep=sys.modules["kernel"];sys.modules["kernel"]=oldm
oldv.loader.exec_module(older)
sys.modules["kernel"]=keep

physical=list(older.coords[:4])+[older.box[4]]
for i in (1,2,3):
    X=physical+[older.free[i]]
    V=[D(val,tuple(arb(int(j==k))for k in range(6)))for j,val in enumerate(X)]
    F,d=ndim6(V,dQ,sqrt,True)
    eps=d["eps"]
    assert 0 in eps.x and abs(eps.x)<aQ("1e-35")
    assert all(0 in a.x and abs(a.x)<aQ("1e-35")for a in F)
    actualrank=d["rank"].x
    assert 0 not in actualrank
    assert all(0 not in v.x for v in d['tR']+d['tT']+list(d['tW']))
    oldalpha= -older.G0[0]/(older.g_r*older.G1[0])
    assert 0 in d['tT'][-1].x-oldalpha and abs(d['tT'][-1].x-oldalpha)<aQ("1e-36")
    rows=[list(v.d)for v in F]
    ads=arb_mat(rows+[list(eps.d)]).det()
    assert 0 not in ads
    vdet=[arb_mat([[v for j,v in enumerate(row)if j!=k]for row in rows]).det()for k in range(6)]
    signs=[1 if a>0 else -1 if a<0 else 0 for a in vdet]
    cc=max(range(6),key=lambda k:float(abs(vdet[k].mid())))
    assert 0 not in vdet[cc]
    slope=(-1)**(5+cc)*ads/vdet[cc]
    assert 0 not in slope
    assert slope>aQ("-4.735") and slope<aQ("-4.734")
    print("actual new r free index",i+1,"strict real donor rank sign", 1 if actualrank>0 else -1,
          "five-column minors",signs,"transverse release sign",1 if ads>0 else -1,
          "selected gauge",cc,"slope enclosure",slope.str(7))
    print("clock seed",*[a.str(18)for a in X])
