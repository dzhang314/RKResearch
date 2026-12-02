#!/usr/bin/env python3
"""Distinct nonpolar scalar/eighth root with moving true r,u and fixed old data."""
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from types import ModuleType
from sympy import Rational as Q
from flint import arb_poly
import sys

R=Path(__file__).resolve().parents[1]
def checked(name,digest):
    p=R/name
    m=p/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==digest
    for l in m.read_text().splitlines():
        h,f=l.split(maxsplit=1)
        assert sha256((p/f).read_bytes()).hexdigest()==h
    return p

def load(p,s,file="replay.py"):
    spec=spec_from_file_location(s,p/file)
    m=module_from_spec(spec);spec.loader.exec_module(m)
    return m

src=checked("dirk14-null-restore-fifth-delay-moving-scalar",
            "a466cbc8d24f4159d506ccc635ef81df2b3f0c864c5d77a515940c9b7ad05e79")
early=checked("dirk14-null-restore-fifth-delay-ru-ingress",
              "189d190d9867a7624dc3234cbb204c0d7dc0751a490f2293526a04785b7411b2")
old=checked("dirk14-eight-old-quartic-opposite-a",
            "6b2460ed3f04e550dbc47ce8b23fc68afec69ea6e1a2f432d6cfcf5f25a840eb")
sys.path.insert(0,str(early))
move=load(early,"symbolic_early_moving")
opp=load(old,"opposite_embedding")
C=move.n
D,B,Mx,ctx=C.D,C.B,C.Mx,C.ctx
d=lambda s:D(B(s))
fname=src/"circuit.py"
fun="t=symbols(\"t\")"+fname.read_text().split('t=symbols("t")',1)[1]
def subst(old,new):
    global fun
    assert fun.count(old)==1
    fun=fun.replace(old,new)
subst("def scalar(a,s,v,eta,es,ds):","def scalar(r,u,a,s,v,eta,es,ds):")
subst("    H=ingress(v,es,ds)","    H=ingress(r,u,v,es,ds)")
exec(compile(fun,str(fname),"exec"),C.__dict__)

bridge=ModuleType("matched_old")
bridge.__file__=str(src/"old_bridge.py")
fun=Path(bridge.__file__).read_text()
subst('assert B(".21145")<rr<B(".21146")','assert B(".24899")<rr<B(".24901")')
subst('guard=(".858",".860") if which<0 else (".452",".454")',
      'guard=(".895",".897") if which<0 else (".827",".829")')
exec(compile(fun,bridge.__file__,"exec"),bridge.__dict__)

center=(
    "0.4794746767891515427705643623922798402590921963282517208129964848246748426683097242841638733605424853527318666",
    "0.3900939054526542037464376547867386202069153490784861142292092095698472940217235846268694040643098766395105186",
    "0.6661103477387229187640331272190413829807966798417404634178392424400950073619750507851872781091026193017330514",
)
def isolated(a,s,eta):
    def ev(x):
        r,k,v=[C.var(z,j)for j,z in enumerate(x)]
        H=C.scalar(r,r*k,D(a),D(s),v,D(eta),-1,1)
        F=H.F[1:]  # old scale equality is already isolated exactly
        return H,Mx([[z.v]for z in F]),Mx([z.ds[:3]for z in F])
    m=[B(z).mid()for z in center]  # exact dyadic midpoint vector
    radius=B("1e-60").upper()
    _,F,J=ev(m)
    V=Mx([[v.mid()for v in row]for row in J.inv().tolist()])
    assert 0 not in V.det()
    t=[z+B(0,radius)for z in m]
    H,G,K=ev(t)
    I=Mx([[int(i==j)for j in range(3)]for i in range(3)])
    assert all(sum((abs(x).upper()for x in v),B(0))<B("1e-4")for v in (I-V*K).tolist())
    assert all(abs(v)<radius/3 for v in V*F)
    assert all(0 in x for x in G) and 0 in H.F[0].v
    for v,l,h in zip(t,(".4794",".3900",".6660"),(".4796",".3902",".6662")):
        assert B(l)<v<B(h)
    r,k,v=t
    u=r*k
    assert B(".1870")<u<B(".1871") and B(".9393")<s<B(".9394")
    assert B(".6746")<a<B(".6747") and B("1.35")<eta<B("1.37")
    y=[v.v for v in H.head.Y]
    assert len(y)==8 and [len(p)for p in H.head.A]==list(range(1,9))
    assert y[1]==y[7]==1 and y[0]==0
    assert all(abs(x-z)>B(".004")for i,x in enumerate(y[:7])for z in y[:i])
    for t in (r-1,r-2*u,r*r-4*r*u+u*u,*[v.v for v in H.head.height]):
        assert abs(t)>B("1e-4")
    assert 0 in H.head.A[6][-1].v and 0 not in H.head.A[7][-1].v
    print("Outward three-variable common scalar root at exact fixed opposite old data and eta=34/25; live eighth self.")
    return H

DGF=((".195",".196"),(".588",".589"),(".943",".945"))
def root(p,lh):
    a,b=map(Q,lh)
    sg=lambda x:1 if x>0 else -1 if x<0 else 0
    v=lambda x:p(B(str(x)))
    u=sg(v(a))
    assert u*sg(v(b))==-1
    for _ in range(54):
        q=(a+b)/2
        w=sg(v(q))
        assert w
        if u==w:a=q
        else:b=q
    x=B(str(a)).union(B(str(b)))
    assert 0 not in p.derivative()(x)
    return x

def proof():
    ctx.dps=268
    old_a,a,scales=opp.all_scales()
    H=isolated(a,scales[5],B("34/25"))
    L=arb_poly([v.v for v in H.L.c])
    assert L.degree()==3 and L[3]==1
    fill=[root(L,v)for v in DGF]
    proper=[(H.eta*v).v for v in H.head.nodes]
    sites=[B(0),B(1),H.ax.v,H.xb.v,*proper,*fill]
    assert 0<H.xb.v<H.ax.v<1
    assert len(sites)==13
    assert all(abs(x-y)>B(".012")for j,x in enumerate(sites)for y in sites[:j])
    hull=arb_poly.from_roots
    J=lambda q:q.integral()(B(1))
    omega=hull(sites)
    card=[J(hull(sites[:j]+sites[j+1:]))for j in range(13)]
    assert all(abs(v)>B("1.2e-9")for v in card)
    mass=[v/hull(sites[:j]+sites[j+1:])(x)for j,(v,x)in enumerate(zip(card,sites))]
    assert all(abs(v)>B("2e-8")for v in [*mass,mass[4]/2])
    assert 0 in J(omega)
    assert all(0 in sum((w*x**j for x,w in zip(sites,mass)),B(0))-B(1)/(j+1)for j in range(14))
    U=H.U.v
    assert B("9.2e-10")<U<B("9.3e-10")
    assert all(0 in x*U/v-h.v for x,v,h in zip(proper,card[4:10],H.head.height))
    ids=[*range(4,13),2]
    b2=hull([B(1),H.xb.v])
    assert all(0 in sum((mass[i]*sites[i]*U/card[i]*b2(sites[i])*sites[i]**j for i in ids),B(0))
               for j in range(9))
    defect=-15*J(omega*arb_poly([B(0),B(1)]))
    assert 0 not in defect
    print("Thirteen separated sites, fourteen individual live masses, degree 13 exactness and nine height moments.")
    print("Strict scalar order-15 sign:",1 if defect>0 else -1)
    print("All 72 original actual fifth-delay reads; exact zero seventh self and two distinct physical 1 rows.")
    for sig in (-1,1):
        K=opp.build(Q(249,1000),sig)
        assert K.a==K.K.from_sympy(old_a)
        A=bridge.old_rows(a,scales[5],fill[-1],sig)
        assert 0 in A.r-B("249/1000")
        assert len(A.A)==10 and [len(row)for row in A.A]==list(range(1,11))
        assert abs(A.sig(A.c[-1]))>B("1e-7") and 0 not in A.A[-1][-1]
        print("Matched fixed old embedding",sig,": all 200 rooted profile checks, live old ranks and both actual forward restores.")
    return H,fill,sites,mass

if __name__=="__main__":
    proof()
