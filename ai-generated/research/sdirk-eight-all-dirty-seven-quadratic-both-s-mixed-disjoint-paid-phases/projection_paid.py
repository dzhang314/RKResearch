"""Curvature-free exact paid quadratics for the true mixed-count phases."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-star-end'))
from projection_star import *
def regular_paid(front,rear):
    rows,masks=frame(front,rear,'regular')
    masks=no_odd(front,masks);gs=sum(masks.values(),[])
    def put(name,P):
        assert P and not strip(ip(P.d),gs).total_degree()
        q=ip(P.n);masks[name]=[q];gs.append(q)
    p,q,fp,fq,_=front_pair(front)
    A0,AA=L4(p)/fp,L4(q)/fq
    W1=(AA-A0)/(q-p);W0=A0-p*W1
    D2=(2*L0-W0)/(p*q)
    Dp=lambda y:W0+W1*y+D2*(y-p)*(y-q)
    if front=='A':
        g=(3*u-2)/D(u)
        Ep=lambda y:O/2+y-y*y/2+g*y*(y-u)
    else:Ep=lambda y:O/2+y-y*y/2
    assert not (Ep(Z)-O/2) and not (Ep(p)-fp) and not (Ep(q)-fq)
    assert not (Dp(Z)-2*L0) and not (Dp(p)-A0) and not (Dp(q)-AA)
    M=cubic(p,q);m0,MH=M[0],ev(M,H);r=r0
    la=MH*r/(m0*(r-H))
    th=la/2-Ep(H)
    assert th and not strip(ip(th.d),gs).total_degree()
    assert not strip(ip(th.n),masks['nonzero_Delta']+gs).total_degree()
    raw=2*L0-la*Dp(H)
    put('beta_nonzero',raw)
    ts,gr,gt,_=rear_pair(rear,H-r)
    t=H-ts
    ES=rows[1]
    if rear=='A2':
        v=H-r
        z=ev(M,t)-8*ev(M,r)
        put('paid_graph_t',z)
        gt=-z/(2*MH)
        ES=ip((D(v)*z+N(v)*MH).n)
    def eq(y,f):
        return (la*Dp(y)-L4(y)/f)*th+raw*(la*f-Ep(y))
    Er,Et=eq(r,gr),eq(t,gt)
    if rear=='S':
        assert not (gr-gt)
        Et=(Er-Et)/(r-t)
    assert all(not strip(ip(x.d),gs).total_degree() for x in (Er,Et))
    pp=[strip(x,gs) for x in [rows[0],ES,ip(Er.n),ip(Et.n)]]
    if front=='S':
        pp=list(map(fold,pp))
        masks={key:[fold(x) if swap(x)==x else fold(x*swap(x)) for x in vs] for key,vs in masks.items()}
    print('paid frame',front,rear,[x.degrees() for x in pp],flush=True)
    return pp,masks
