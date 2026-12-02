"""Independent timing-kernel check on the exact fixed terminal fixture."""
from pathlib import Path
from hashlib import sha256
import os,sys
base=Path(os.environ.get("RK_CONTACT",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-old-eleven-scalar-terminal-contact")))
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="e7077fd69f85e46b46b2551438f2676fd8c9d9c196f58f5324836063caefeb58"
for row in (base/"MANIFEST.sha256").read_text().splitlines():
    h,n=row.split()
    assert sha256((base/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
import physical
from verify import aQ,p,u,t,r,free
from general import final_test
from first_scaled import first
old=[];moved=[]
for v in range(5,9):
    tr=tuple(set(range(5,9))-{v})
    tr=tuple(sorted(tr))
    F,oval=final_test(p,aQ(1,4),aQ(1,2),u,t,r,free,aQ,tr)
    G,gval=final_test(p,aQ(1,4),aQ(1,2),u,t,r,free,aQ,tr,interleaved=True)
    H,hval=first(p,aQ(1,4),aQ(1,2),u,t,r,free,aQ,v)
    assert any(0 not in x for x in oval["cross"])
    assert any(0 not in x for x in gval["cross"])
    assert all(0 not in x for x in (F[-1],G[-1],H[-1],hval["g"][-1]))
    assert 0 in H[-1]-G[-1]*hval["g"][-1]
    old.append(F[-1]);moved.append(G[-1])
assert all(0 in a*moved[0]-b*old[0]for a,b in zip(old,moved))
print("actual fixed anchor: all four sixth gates projectively identical under the guarded r/w timing swap")
