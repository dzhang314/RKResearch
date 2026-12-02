#!/usr/bin/env python3
"""Both distinct actual separated-fifth roots at one rational moving head."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from types import ModuleType
import sys

P=Path(__file__).resolve().parents[1]/"dirk14-null-restore-fifth-delay-ru-ingress"
M=P/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="189d190d9867a7624dc3234cbb204c0d7dc0751a490f2293526a04785b7411b2"
for l in M.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((P/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
spec=spec_from_file_location("literal_moving_early",P/"replay.py")
old=module_from_spec(spec);spec.loader.exec_module(old)
# Only the sign selecting the other root of the same unsquared polynomial changes.
s=old.prog
l="w=(-b-(b*b-4*c).sqroot())/2"
assert s.count(l)==1
s=s.replace(l,"w=(-b+(b*b-4*c).sqroot())/2")
new=ModuleType("other_fifth")
new.__file__=str(old.path)
exec(compile(s,new.__file__,"exec"),new.__dict__)
B,D,ctx=old.n.B,old.n.D,old.n.ctx
ctx.dps=250

def proof():
    B0=lambda v:D(B(v))
    r,k,v=map(B0,("959/2000","3901/10000","6661/10000"))
    u=r*k
    W=[]
    for n,bw,bw_self in ((old.n,(".488",".490"),("1.74","1.76")),
                          (new,(".617",".618"),("1.86","1.88"))):
        H=n.ingress(r,u,v,-1,1)
        Y=[x.v for x in H.Y]
        assert H.Y[2] is r and H.Y[3] is u and H.Y[5] is v
        assert [len(a)for a in H.A]==list(range(1,9))
        assert Y[0]==0 and Y[1]==Y[-1]==1
        assert all(abs(x-y)>B(".007")for j,x in enumerate(Y[:-1])for y in Y[:j])
        assert all(abs(h.v)>B("1e-4")for h in H.height)
        assert H.H[1].v==0 and (0 not in H.H[-1].v) and H.G[1].v>0 and H.G[-1].v<0
        assert 0 in H.A[6][-1].v and 0 not in H.A[-1][-1].v
        assert B(bw[0])<H.w.v<B(bw[1])
        assert B(bw_self[0])<H.A[-1][-1].v<B(bw_self[1])
        assert H.H[-2].v<0 if n is old.n else H.H[-2].v>0
        W.append(H.w.v)
        print("Actual separated fifth in",bw,": all 72 original reads; zero seventh self, live eighth self and both distinct physical 1 rows.")
    assert W[1]-W[0]>B(".12")
    print("Two distinct simple roots of the same unsquared fifth-contact quadratic, with no scalar attachment inferred.")
if __name__=="__main__":
    proof()
