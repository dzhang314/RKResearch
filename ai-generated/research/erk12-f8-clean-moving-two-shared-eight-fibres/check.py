"""Exact independent cold check of eight additional isolated scalar fibres and all their high pairs."""
import json
import os
import sys
from hashlib import sha256
from itertools import permutations
from math import prod
from pathlib import Path

from flint import arb,arb_mat
base = Path(os.environ.get("RK_TWO_SHARED_PACKET",str(Path(__file__).resolve().parent.parent/"erk12-f8-clean-moving-two-shared-root")))
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="fd0b33f1f62b53799595373572cc9558bcb10a5e3db3ff51d281903dfe974562"
for row in (base/"MANIFEST.sha256").read_text().splitlines():
    d,name=row.split()
    assert sha256((base/name).read_bytes()).hexdigest()==d
sys.path.insert(0,str(base))
from kernel import use4
from verify import aQ, rq, D, dQ, poly, ev, J, o, z
sys.path.insert(0,str(Path(__file__).resolve().parent))
from forward import QH, cc, syl
data=json.loads(Path(__file__).with_name("boxes.json").read_text())
assert len(data)==8
assert all(any(abs(aQ(x)-aQ(y))>aQ("2e-90")for x,y in zip(D["center"],E["center"]))
           for i,D in enumerate(data) for E in data[:i])

def isolated(cert):
    cx=cert["center"]
    cp=[[aQ(v) for v in rr]for rr in cert["inverse"]]
    rad=rq(1,10**90)
    box=[arb(rq(v),rad)for v in cx]
    dc=use4([D(aQ(v))for v in cx],dQ)
    df=use4([D(v,tuple(arb(int(i==j))for j in range(5)))for i,v in enumerate(box)],dQ)
    for i,row in enumerate(cp):
        assert abs(sum(a*b.x for a,b in zip(row,dc))) < aQ("1e-108")
        assert sum(abs(sum(a*b.d[j] for a,b in zip(row,df))-int(i==j))for j in range(5)) < aQ("1e-36")
    rr,Q4,A,ds,ps,shape,Cf,star,phi,gv,pr,T0,T1,G0,G1=use4(box,aQ,True)
    def sharp(l,h):
        a,b=ev(Q4,aQ(l)),ev(Q4,aQ(h))
        assert (a>0>b)or(b>0>a)
        return arb((rq(l)+rq(h))/2,(rq(h)-rq(l))/2)
    free=[sharp(*B)for B in cert["brackets"]]
    assert 0 not in Q4[-1]
    live=[j for j,x in enumerate(free)if x.contains(box[4])]
    assert len(live)==1 and all(not x.overlaps(box[4])for j,x in enumerate(free)if j!=live[0])
    Y=A[:4]+free
    order=sorted(Y+[z,o],key=lambda a:float(a.mid()))
    assert all(P+aQ(".0045")<Q for P,Q in zip(order,order[1:]))
    tail=[j for j in range(4,8)if j!=4+live[0]]
    a,b=[Y[i]/A[0] for i in tail[:2]]
    aa=b*(b-a)/(a*(2-3*a))
    tau,t,g,k,beta,ts,tu=shape
    dt=ds[0]*Cf[0]*(tau-t)/(Cf[3]*(tau-1))
    pt=(ps[0]*Cf[0]*(box[0]-t)+ps[1]*Cf[1]*(t-1))/(Cf[3]*(box[0]-1))
    assert all(0 not in v for v in (
        *ds, ds[0]+o/6, ps[0]*dt-pt*ds[0], *Cf, gv, G1[0], star, tau, a,b,a-b,3*a-2,3*b-2,aa,a*aa-b*b/2, g,k,beta,ts,tu,
        *pr
    ))
    alpha=-G0[0]/(G1[0]*gv)
    assert 0 not in alpha and 0 in G0[1]+alpha*G1[1]*gv
    for n,s in zip(T0,T1):
        assert 0 not in n/gv+alpha*s
    return Y,tail,live[0]

def signs_at(Y,tail):
    g=[];mass=[];Qd=[]
    for j,y in enumerate(Y):
        other=[r for i,r in enumerate(Y)if i!=j]
        g.append(J(poly([z,o,*other])))
        Qd.append(prod(y-r for r in other))
        mass.append(g[-1]/(y*(y-1)*Qd[-1]))
    assert all(v.is_finite() and abs(v)>aQ("4e-8") for v in mass)
    for u in (z,o):
        f=poly([o-u,*Y])
        assert abs(J(f)/ev(f,u))>aQ("4e-8")
    R=[1/v for v in g]
    A=arb_mat([[sum(v**(i+j)*s/(v*d)for v,s,d in zip(Y,R,Qd))for j in range(3)]for i in range(3)])
    assert 0 not in A.det()
    W2=[u[0] for u in A.solve(arb_mat([[o],[o],[o]])).tolist()]
    shape=[ev(W2,y)/(y*d*b)for y,d,b in zip(Y,Qd,mass)]
    assert all(0 not in shape[i] for i in tail)
    X=[1-y for y in Y]
    res=[]
    for i,j in permutations(tail,2):
        V=[a-shape[i]/shape[j]*b for a,b in zip(QH(X[i]),QH(X[j]))]
        w=[V[k+1]-X[j]*V[k]for k in range(3)]
        k=0
        assert 0 not in w[k]
        f=[]
        for h in (1,2):
            pp=[w[k]*(x1-X[j]*x0)-w[h]*(v1-X[j]*v0)
                for v0,v1,x0,x1 in zip(cc[k],cc[k+1],cc[h],cc[h+1])]
            while pp[-1].is_zero():pp.pop()
            assert 0 not in pp[-1]
            f.append(pp)
        assert [len(p)-1 for p in f]==[8,9]
        D=syl(*f).det()
        assert 0 not in D
        res.append("+" if D>0 else "-")
    return "".join(res)

for i,c in enumerate(data,2):
    Y,tail,r=isolated(c)
    signs=signs_at(Y,tail)
    print("fibre",i,"same five true scalar gates, r quartic index",r+1,"all six actual high signs",signs)
print("eight exact additional guarded scalar fibres; 48 original physical high pair failures")
