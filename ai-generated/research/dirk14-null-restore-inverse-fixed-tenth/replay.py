#!/usr/bin/env python3
"""Both actual fixed-tenth receiver signs, on the exact ninth root."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path

R=Path(__file__).resolve().parents[1]
p=R/"dirk14-null-restore-inverse-ninth-joint"
m=p/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="980f963953e7f1512b950129b1abd02544b53274b064eb5b50e08cacf4f768b1"
for l in m.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((p/f).read_bytes()).hexdigest()==h
s=spec_from_file_location("literal_ninth_root",p/"replay.py")
old=module_from_spec(s);s.loader.exec_module(old)
B,D,Z,I,J,hull,dot,nz,solve=[getattr(old,x)for x in ("B","D","Z","I","J","hull","dot","nz","solve")]

bounds=(
    (("1.897","1.899"),("9.94","9.96"),(".3751",".3755"),("1.6e-16","1.8e-16")),
    (("-.000733","-.000730"),("-.00384","-.00383"),(".2727",".2730"),("2.4e-19","2.7e-19")),
)
def check(box,el):
    return all(B(l)<x<B(h)for (l,h),x in zip(box,el))
def proof():
    q=old.proof()
    T=q.T
    eta=nz(T.eta.v)
    Y,G,H=q.Y+[T.t.v],q.G+[Z],q.hh+[T.h.v]
    rec=[eta*T.t.v,*q.spare]
    assert [len(a)for a in [*q.rows,q.A9]]==list(range(1,10))
    for k,x in enumerate(q.spare):
        j=11+k
        M=J(hull(q.sites[:j]+q.sites[j+1:]))(I)
        y=x/eta
        h=nz(x*nz(T.U.v)/nz(M))
        delta=q.lam(hull(rec[:k+1]+rec[k+2:]))/nz(q.receiver)
        expected=[f(x)+f[5]*hull(q.xp[:6])(x)*delta for f in q.fts]
        xx,hh=Y+[y],H+[h]
        F=[[u**j for u in xx]for j in range(7)]+[G+[Z],hh,[u*v for u,v in zip(xx,hh)]]
        lo=[a.v for a in q.H.td(D(y),old.C.Z,D(h))]
        assert len(lo)==9
        rhs=lo[:6]+[y**7/7+h*expected[0]]+lo[6:]
        row=solve(F,rhs)
        m=old.Mx(F).det()
        assert len(row)==10 and all(0 in dot(row,u)-v for u,v in zip(F,rhs))
        act=[dot(row,[u**j*v for u,v in zip(xx,hh)])/h for j in (2,3)]
        assert check(bounds[k],[act[0]-expected[1],act[1]-expected[2],row[-1],m])
        print("Actual tenth receiver",k+1,": two strict high differences, live self and P6+g+h+Yh pivot:",bounds[k])
    print("No tenth at either unused receiver of this exact fixed joined ninth.")
if __name__=="__main__":
    proof()
