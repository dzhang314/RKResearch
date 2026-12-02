#!/usr/bin/env python3
"""Exact rejection of the tempting opposite-a regular ninth collision."""
from hashlib import sha256
from pathlib import Path
from types import ModuleType

R=Path(__file__).resolve().parents[1]
d=R/"dirk14-eight-old-quartic-high-control-rank"
pin=d/"SHA256SUMS"
assert sha256(pin.read_bytes()).hexdigest()=="a4a358918dc6227a243f9d1a7357990e49cedda4a5f76d98430596310afd83a5"
for row in pin.read_text().splitlines():
    h,p=row.split(maxsplit=1)
    assert sha256((d/p).read_bytes()).hexdigest()==h
path=d/"circuit.py"
s=path.read_text()
# Change two actual explicitly chosen radicals, and remove only the
# separated-ninth guard in the algebraic extension to diagnose feasibility.
base="""    return SimpleNamespace(low=low,high=[clock,amp],tx=tx,h9=h9,old=a,L3=L3)"""
add="""    e6=E*(X-w)
    om=W*E*L
    mo=P([sum((om[k]/(k-i) for k in range(i+1,14)),Z) for i in range(13)])
    U=eta**3*alpha
    pp=P([p[k]/eta**k for k in range(7)])
    QH=(mo*pp-X*U).quo(X*e6)
    nu=((X/eta-m)*QH-mo*n/eta**7)(tx)
    return SimpleNamespace(low=low,high=[clock,amp],tx=tx,old=a, L3=L3,
        amp_quot=nu,card=mo(tx), nodes=H.nodes+[w/eta], y9=t,
        shape=phi,ax=ax,bx=xb,ratio=a*foot,amp_pivot=d(t),cofactor=U)"""
for a,b in (
    ("a=rat(1,2)-(rat(1,8)","a=rat(1,2)+(rat(1,8)"),
    ("v=(-b-(b*b-4*c).sqroot())/2","v=(-b+(b*b-4*c).sqroot())/2"),
    ("guard(t*M(t)*(t-m))","guard(t*(t-m))"),
    (base,add),
):
    assert s.count(a)==1
    s=s.replace(a,b)
C=ModuleType("opposite_regular_ungapped")
C.__file__=str(path)
exec(compile(s,str(path),"exec"),C.__dict__)
B=C.B
C.ctx.dps=300

center=(
    "0.232639639816973034888635711174134052468061865285189695546869517118787297997059431709802702189219026691542",
    "1.45905833270846063388633977820163112738730087437221364722065449913880958167333328016455968983725689189511",
    "0.934253532701775541012378812087692461460751138842369391750458611189528603626436271637674227639108302008313",
    "2.72016246690684931571464617563480057694123915547646290336162806620136506095820490313047582997819472456190",
    "0.146460142546814330843359335273534213812982080555340896834495940641531546684211352371105636659446304630070",
    "0.607659329344894240813159075983069964144875360782348338924954206631008702678211385526447637582762541558357",
)
def ev(xs):
    out=C.circuit(*(C.var(x,i) for i,x in enumerate(xs)))
    F=out.low+out.high
    return out,C.mat([[f.v]for f in F]),C.mat([f.ds for f in F])

def proof():
    m=[B(t).mid() for t in center]
    assert all(t.is_exact() for t in m)
    _,F,J=ev(m)
    M=C.mat([[x.mid() for x in r]for r in J.inv().tolist()])
    C.nz(M.det())
    radius=B("1e-72")
    tx=[t+B(0,radius.upper()) for t in m]
    g,G,K=ev(tx)
    EM=C.mat([[int(i==j)for j in range(6)]for i in range(6)])-M*K
    assert all(sum((abs(t).upper()for t in r),B(0))<B(".001") for r in EM.tolist())
    assert all(abs(t)<radius/3 for t in M*F)
    assert all(0 in x for x in G)
    assert B("-.000406")<g.amp_quot.v<B("-.000404")
    assert B("8e-10")<g.card.v<B("1.1e-9")
    C.guard(g.amp_pivot); C.guard(g.cofactor);C.guard(g.tx)
    assert 0<g.bx.v<g.ax.v<1 and 0<g.ratio.v<1
    eta=C.D(tx[4]);Y0=g.nodes
    r=C.D(tx[1])
    assert 0 in (g.y9-r).v
    assert 0 in (Y0[1]-r).v
    for i,t in enumerate(Y0):
        if i!=1:C.guard(g.y9-t)
    L2=C.dd(g.L3,g.tx,3)
    q0,q1=L2[0],L2[1]
    qq=(q1*q1-4*q0).sqroot()
    rest=[(-q1-qq)/2,(-q1+qq)/2]
    xs=[C.Z,C.I,g.ax,g.bx,*[eta*v for v in Y0],*rest]
    assert len(xs)==12
    for j,t in enumerate(xs):
        for v in xs[:j]:C.guard(t-v)
    def lam(q):
        j=(g.shape*q).J()
        return (1-g.ratio)*(j(g.ax)-j(C.I))-g.ratio*(j(g.bx)-j(g.ax))
    C.guard(lam(g.L3))
    print("Strict outward contraction for all six unguarded regular equations.")
    print("Separated-amplitude quotient strictly in (-.000406,-.000404); this unguarded root forces x9=eta*r.")
    print("Degree-12 distinct hull integral strictly in (8e-10,1.1e-9); no scalar quadrature on these nodes at any weights.")
    print("Other physical labels and both unassigned scalar roots are separated; no regular ninth claimed.")

if __name__=="__main__":
    proof()
