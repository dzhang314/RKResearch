#!/usr/bin/env python3
"""Exact scalar confluence identity and literal separated branch agreement."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from types import ModuleType
import sys
from adjugate_receipt import proof as exact_adjugate
from newton import cleared_top

R=Path(__file__).resolve().parents[1]
def pin(name,expected):
    p=R/name
    m=p/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==expected
    for l in m.read_text().splitlines():
        h,f=l.split(maxsplit=1)
        assert sha256((p/f).read_bytes()).hexdigest()==h
    return p

def load(p,n):
    spec=spec_from_file_location(n,p/"replay.py")
    old=module_from_spec(spec);spec.loader.exec_module(old)
    return old

path=pin("dirk14-null-restore-fifth-delay-opposite-moved-ingress",
         "5ff4b9df33f1d66b5063ae18a7be2e0b87fafdd23a6354e0db1a649de2ffbbaf")
lower=load(path,"literal_common_source")
fname=lower.src/"circuit.py"
key='t=symbols("t")'
tail=key+fname.read_text().split(key,1)[1]
def replace(t,a,b):
    assert t.count(a)==1
    return t.replace(a,b)
tail=replace(tail,"def scalar(a,s,v,eta,es,ds):","def scalar(r,u,a,s,v,eta,es,ds):")
tail=replace(tail,"    H=ingress(v,es,ds)","    H=ingress(r,u,v,es,ds)")
source=replace(lower.move.prog+tail,"chart.DIM=4","chart.DIM=6")
C0=lower.C
B,D,ctx=C0.B,C0.D,C0.ctx
ctx.dps=250

def branch(sign,confluent):
    t=source
    label="    w=(-b-(b*b-4*c).sqroot())/2"
    if confluent:
        a=t.index(label)
        b=t.index('\nt=symbols("t")',a)
        t=t[:a]+f'''    w=(-b+({sign})*(b*b-4*c).sqroot())/2
    e=a0/V(w)
    p5=p+e*M
    hw=p5(w)
    Yproper=[I,r,u,z,v,w]
    g2=-rat(1,6)
    q6=(X-1)*p5
    lc=q6[6]
    ql=q6-X**6*lc
    S=lambda q:6*((q(Z)+q(I))/2-J(q)(I))
    R1=M*(X-w)
    ell=R1(I)
    guard(ell)
    def P6(h):
        return p5+R1*((h/2-p5(I))/ell)
    def fun(h):
        aa=[rat(1,j+1)+g2*S(X**j)+h*T(X**j)(I)for j in range(6)]
        aa.append((h*(R(I)-Q0(I))-J(ql)(I)-g2*S(ql)-h*T(ql)(I))/lc)
        return dp(P6(h).c,aa)-3*h*(g2/2+h)-h*Q0(I)
    hd=sq(*quad(fun),ds)
    p6=P6(hd)
    qh=p6.quo(X,True)
    return SimpleNamespace(nodes=Yproper,height=[hd/2,hr,hu,hz,hv,hw],
                           p6=p6,qh=qh,w=w,h=hd,v=v,la=la,P=P0,C=C,R=R,Q=Q0)
'''+t[b:]
        a=t.index('    hs=prod(H.height)')
        b=t.index('    V=lins(gram,mo[:3])',a)
        r='''    hs=prod(H.height)
    top,det=cleared_top(H.nodes,H.qh.c,6)
    ny=prod(H.nodes)
    assert 0 in (ny*det-hs).v
    mo=[ny*eta**j*q for j,q in enumerate(top)]
'''
        t=t[:a]+r+t[b:]
    elif sign>0:
        t=replace(t,label,"    w=(-b+(b*b-4*c).sqroot())/2")
    d=ModuleType("branch")
    d.__file__=str(fname)
    d.cleared_top=cleared_top
    exec(compile(t,d.__file__,"exec"),d.__dict__)
    d.chart.DIM=6
    return d

def proof():
    exact_adjugate()
    _,a,ss=lower.opp.all_scales()
    s=ss[5]
    d=lambda x:B(x)
    r,k,v,eta=map(d,("959/2000","3901/10000","6661/10000","34/25"))
    for w in (-1,1):
        direct,co=branch(w,False),branch(w,True)
        ctx.dps=250
        for es,ds in ((-1,1),(-1,-1),(1,1),(1,-1)):
            rr,kk,aa,ss,vv,eta0=[co.var(x,j)for j,x in enumerate((r,k,a,s,v,eta))]
            z=(rr,rr*kk,aa,ss,vv,eta0,es,ds)
            H,N=direct.scalar(*z),co.scalar(*z)
            p=N.head.p6
            assert 0 in p(co.Z).v
            for x,h in zip(H.head.nodes,H.head.height):
                assert 0 in (p(x)-h).v
            assert all((0 in (x-y).v) and all(0 in z for z in (x-y).ds)
                       for x,y in [(H.U,N.U),(H.head.h,N.head.h),(H.head.w,N.head.w),
                                   *zip(H.F,N.F),*zip(H.L.c,N.L.c),*zip(H.head.height,N.head.height)])
            assert all(abs(z.v)>B("1e-5")for z in H.head.height)
            nz=H.head.nodes
            assert all(abs((x-y).v)>B(".003")for j,x in enumerate(nz)for y in nz[:j])
            print("Exact-identity scalar and derivative overlap; literal 72-row replay for radicals:",w,es,ds)
    print("No claim of physical rows at repeated proper labels, singular heights, or a new exact scalar zero.")
if __name__=="__main__":
    proof()
