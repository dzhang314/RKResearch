#!/usr/bin/env python3
"""Original C3-only drop at the V'=-1 delayed separated head."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from types import ModuleType
import sys

R=Path(__file__).resolve().parents[1]
p=R/"dirk14-null-restore-fifth-delay-ru-ingress"
m=p/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="189d190d9867a7624dc3234cbb204c0d7dc0751a490f2293526a04785b7411b2"
for l in m.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((p/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(p))
sp=spec_from_file_location("rational_original_head",p/"replay.py")
old=module_from_spec(sp);sp.loader.exec_module(old)

def branch(sg):
    s=old.prog
    e="    eps=sq(*quad(q),es)"
    f='''    eps=(Q0[1]+1)/P0[1]
    vr=oldp+eps*oldM
    Vq=Q0+6*vr(I)-la*vr[3]-P0*vr[4]
    assert 0 in (Vq[1]+1).v
    guard(eps)
    vm=(J(vr)-vr*Vq).quo(oldM,True).cut(1)
    guard(vm[1])
    v=-vm[0]/vm[1]
'''
    assert s.count(e)==1;s=s.replace(e,f.rstrip())
    e='    guard(C[3])'
    assert s.count(e)==1;s=s.replace(e,'    assert 0 in C[3].v')
    e='    w=(-b-(b*b-4*c).sqroot())/2'
    assert s.count(e)==1;s=s.replace(e,f'    w=(-b+({sg})*(b*b-4*c).sqroot())/2')
    M=ModuleType("flat_fifth_scalar_cubic")
    M.__file__=str(old.path)
    exec(compile(s,M.__file__,"exec"),M.__dict__)
    return M

def proof():
    for sg,br in ((-1,(".606",".608")),(1,("1.049","1.050"))):
        q=branch(sg)
        q.ctx.dps=210
        for ds in (-1,1):
            H=q.ingress(q.rat(1,2),q.rat(1,5),q.Z,0,ds)
            b=q.B
            y=[t.v for t in H.Y]
            assert [len(r)for r in H.A]==list(range(1,9))
            assert y[0]==0 and y[1]==y[-1]==1
            assert all(abs(a-d)>b(".019")for i,a in enumerate(y[:-1])for d in y[:i])
            assert b(".9804")<y[5]<b(".9806") and b(br[0])<H.w.v<b(br[1])
            assert all(abs(h.v)>b("1e-4")for h in H.height)
            assert 0 in H.C[3].v and b("5.21")<H.R[3].v<b("5.22")
            assert 0 in H.A[6][-1].v and 0 not in H.A[7][-1].v
            assert H.H[1].v==0 and 0 not in H.H[-1].v and H.G[1].v>0>H.G[-1].v
            print("Exact C3-only drop, live R3, and 72 original rows/reads on signs",sg,ds)
    print("No affine scalar solve or higher-stage claim.")
if __name__=="__main__":
    proof()
