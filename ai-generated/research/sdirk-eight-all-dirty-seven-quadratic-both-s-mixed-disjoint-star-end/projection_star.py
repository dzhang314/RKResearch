"""Exact folded star SDD paid quadratic and the original graph."""
from pathlib import Path
import sys
from time import monotonic

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-rank'))
from projection_mixed import *
wH,wu,wr=CZ.gens()
def coeff(P,k,j=2):
    if not P:return CZ.constant(0)
    rows={}
    for t,c in P.to_dict().items():
        if t[j]!=k:continue
        u=list(t);u[j]=0
        rows[tuple(u)]=c
    return CZ.from_dict(rows)
def swap(P):
    return P.compose(wH,2-wu,wr)
def fold(P):
    if not P:return P
    r=swap(P)
    if r==-P:
        P,t=divmod(P,wu-1);assert not t
        r=swap(P)
    assert r==P
    P0=P.compose(wH,wu+1,wr)
    assert all(not (j%2) for i,j,k in P0.to_dict())
    return CZ.from_dict({(i,j//2,k):c for (i,j,k),c in P0.to_dict().items()}).primitive()[1]

def no_odd(front,masks):
    p,q,fp,fq,_=front_pair(front);r=r0
    LP,LQ=L4(p),L4(q)
    mid=(q-h)*LQ*L3(p)-(p-h)*LP*L3(q)
    gs=[p+q-H,p+r-H,q+r-H,2*p-H,2*q-H,2*r-H,mid]
    assert all(gs)
    masks=dict(masks)
    masks['non_odd']=list(map(lambda p:ip(p.n),gs))
    audit=sum(masks.values(),[])
    assert all(not strip(ip(x.d),audit).total_degree() for x in gs)
    return masks
def star(rear):
    assert rear in ('S','A3','A2')
    rows,masks=frame('S',rear,'regular')
    masks=no_odd('S',masks);support=sum(masks.values(),[])
    p,q,f,ff,_=front_pair('S');assert not (f-ff)
    M=cubic(p,q);m0,MH=M[0],ev(M,H);r=r0
    la=MH*r/(m0*(r-H))
    th=H*H-2*H-1+la
    assert th and not strip(ip(th.d),support).total_degree()
    assert not strip(ip(th.n),masks['nonzero_Delta']+support).total_degree()
    dr1=(L4(q)-L4(p))/(q-p);dr0=L4(p)-p*dr1
    c2=(2*L0-dr0/f)/(p*q)
    Q=lambda y:2*L0+(dr1/f-2*c2)*y+c2*y*y
    raw=2*L0-la*Q(H)
    ts,gr,gt,_=rear_pair(rear,H-r);t=H-ts
    def eq(y,f):
        return (la*Q(y)-L4(y)/f)*th+raw*(y*y-2*y-1+2*la*f)
    Er,Et=eq(r,gr),eq(t,gt)
    if rear=='S':
        assert not (gr-gt)
        Et=(Er-Et)/(r-t)
    if rear=='S':
        d4=(r+t-H)*((r-h)**2+(t-h)**2-6*m*m/7)
        assert not (Et - (la*(dr1/f-2*c2+c2*(r+t))-d4/gr)*th-raw*(r+t-2))
    assert all(not strip(ip(x.d),support).total_degree() for x in (Er,Et))
    def remove(P):return strip(P,support)
    out=[remove(x) for x in [rows[0],rows[1],ip(Er.n),ip(Et.n)]]
    regs=[fold(x) for x in out]
    print('front-star simplified',rear,[x.degrees() for x in regs],flush=True)
    gf={key:[fold(x) if swap(x)==x else fold(x*swap(x)) for x in vs] for key,vs in masks.items()}
    return regs,gf
