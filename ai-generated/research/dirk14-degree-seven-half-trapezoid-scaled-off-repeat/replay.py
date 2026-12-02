#!/usr/bin/env python3
"""Literal nonflat off-repeat reverse prefix over the existing exact scalar chart."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from sympy import Rational as Q,expand,symbols

root=Path(__file__).resolve().parents[1]
base=root/"dirk14-degree-seven-half-trapezoid-scaled-jacobi-overlap"
assert sha256((base/"SHA256SUMS").read_bytes()).hexdigest()==(
    "b4cdaf720b9b1e6089d104305922fea0e02aebd28e170d121f454fce714ec4fa"
)
sp=spec_from_file_location("proper_base",base/"replay.py")
prior=module_from_spec(sp);sp.loader.exec_module(prior)
B,Z,O,nz,contains,dot,solve=(
    getattr(prior,k)for k in ("B","Z","O","nz","contains","dot","solve")
)


def exact_repeat_law():
    x,r,q,A,C,delta=symbols("x r q A C delta")
    # Weighted pooled D3 from two actual same-clock donors, not a sign swap
    # of the ordinary single-row diagram.
    e0=A*q**4/4
    er=C*q**3*(q-2*r)/12-A*q**3*(q+r)/6
    assert expand(e0+er-(A+C)*q**3*(q-2*r)/12)==0
    # The self contribution to the projected M D2 is genuinely live.
    v0=q/2+C/A*(delta-x)-x
    assert expand(v0.subs(x,1)-v0.subs(x,0)+(A+C)/A)==0
    print("Exact pooled D3 cancellation and true second-copy self-tap coefficient.",flush=True)


def fixture():
    f=prior.proper_prefix()
    q,r=f["r"],f["s"]
    X=[Z,q,r,q]+f["qs"]
    W=f["weights"]
    bo=W[:5]
    w=[W[5],W[6]/2,W[7],W[6]/2]+W[8:]
    assert len(X)==len(w)==8
    for u in w:nz(u)
    nz(w[1]+w[3])
    for k in range(14):
        contains(dot(bo,[x**k for x in f["ox"]])+dot(w,[x**k for x in X]),O/(k+1))
    Tq,Tr=f["theta"][2:4]
    H=nz(w[1]*q**3/6)

    # The first q is the actual trapezoid. The r row is exactly the
    # ordinary P2 row on its three existing donors, not the old shared row.
    L=[[Z],[q/2,q/2]]
    F=[[x**j for x in (Z,q,r)]for j in range(3)]
    L.append(solve(F,[r,r**2/2,r**3/3]))
    Sr=nz(w[2]*L[2][1]*H/w[1])
    raw_sigma=Sr/nz(Tr)
    dsr=dot(L[2],[x**3 for x in X])-r**4/4
    raw_eta=w[2]*dsr/Tr
    aggregate=solve(F,[q,q**2/2,q**3/3-H/w[3]])
    nz(aggregate[2])
    bbb=(q/2+(w[3]/w[1])*aggregate[1]-(raw_sigma*Tq)/H)/nz(O+w[3]/w[1])
    row=[aggregate[0],aggregate[1]-bbb,aggregate[2],bbb]
    L.append(row)
    assert [len(a)for a in L]==list(range(1,5))
    assert 0 not in (dot(L[1],[x*x for x in X])-dot(row,[x*x for x in X]))

    def D(i,j):
        return w[i]*(dot(L[i],[x**j for x in X])-X[i]**(j+1)/(j+1))

    for j in (0,1):
        for i in range(4):contains(D(i,j),Z)
    for i,h in enumerate([Z,H,Z,-H]):contains(D(i,2),h)
    Sq=H*q/2+w[3]*row[1]*(H/w[1])-row[3]*H
    contains(Sq,raw_sigma*Tq)
    contains(D(1,3)+D(3,3),(w[1]+w[3])*q**3*(q-2*r)/12)
    contains(D(1,3)+D(3,3),raw_eta*Tq)
    nz(raw_sigma);nz(raw_eta)
    print("Degree-thirteen scalar rule retained; the formerly shared old clock is now old-only.",flush=True)
    print("Four new reverse physical rows 0,q,r,q: live opposite D2, nonflat repeated row, and actual pooled M D2/D3 contact.",flush=True)
    return locals()


if __name__=="__main__":
    exact_repeat_law()
    fixture()
