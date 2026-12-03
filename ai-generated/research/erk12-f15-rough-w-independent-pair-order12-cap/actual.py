"""Literal safe size-nine bush and independent size-twelve obstruction."""
from itertools import combinations
from math import comb
from os import environ
from pathlib import Path
from hashlib import sha256
from flint import arb_mat
import sys
P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
S=R/"erk12-f15-rough-w-first-old-contact-eh"
if not S.exists():S=P.parent/S.name
m=(S/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="3beabbbf99a8e0abb292aa7fd626143a40f0359fa3d8339781b6097f93d8ebd2"
for ln in m.decode().splitlines():
    h,n=ln.split()
    assert sha256((S/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(S))
from exact_eh import read
from dep import tab,bd,dot,val,graft,multi,phi_stage,phi_vec,density
from rooted import size,key
sys.path.pop(0)

def verify(name,gen,calc,A,b,D,Q,U,W):
    p=calc(A);T=gen(7);O=bd.O
    def h(v):return [dot(q,v[:15])for q in Q[2:]]
    ss=[h(p(t))for t in T[7]if all(size(u)<=5 for u in t)]
    assert len(ss)==28
    b8=((),)*7;b9=((),)*8
    J,K=h(p(b8)),h(p(b9))
    q=next(a for a in (arb_mat([w,u,J,K]).det()for w,u in combinations(ss,2))if 0 not in a)
    print(name,"actual safe rank four; 4x4 source minor",q.str(19))
    raw=U["raw"];λ=U["lam"]
    pp=p(b9);dc=[dot(r,pp[:15])for r in D]
    for i,y in enumerate(dc):tab.zr(y-int(i==8))
    for i,c in enumerate(raw):tab.zr(pp[15+i]-c**8)
    vh=dot([v[2]for v in W],[dot(r,pp[:15])for r in Q])
    tab.zr(vh-U["wamp"])
    assert 0 not in vh
    t=(b9,);w=p(t)
    d=w[17]-w[14]
    tab.zr(d-vh)
    def E(t):return dot(b,p(t))-O/density(t)
    def M(t,m,up=False):
        return sum((-1)**j*comb(m,j)*E(tuple(sorted(((t,)if up else t)+((),)*j)))for j in range(m+1))
    out=M(t,1,True)-M(t,2)/2
    tab.zr(out+λ[2]*(O-raw[2])**2*d/2)
    assert 0 not in out
    print(name,"actual safe bush9 unary mismatch at raw w",d.str(20),"; original size12 marked obstruction",out.str(20))

if __name__=="__main__":
    tab.read=read
    A,b,rec=tab.build()
    D,Q,old,mu,U,LP,raw,lam,W,UU,N,RR=rec
    verify("graft + scalar",graft,phi_stage,A,b,D,Q,U,W)
    verify("multisets + vectors",multi,phi_vec,A,b,D,Q,U,W)
