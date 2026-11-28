"""Explicit odd-affine low-dimensional physical branches."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-rank'))
from projection_mixed import *
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hl-residual'))
from field_fmpq import Field

SLICES=('pcenter','qcenter','rcenter','pq','pr','qr')
def cut(front,rear,mode,prepared=None):
    rows,m=frame(front,rear,'regular') if prepared is None else prepared
    p,q,*_=front_pair(front)
    if mode=='pcenter':xx,yy=2*p,r0
    elif mode=='qcenter':xx,yy=2*q,r0
    elif mode=='pq':xx,yy=p+q,r0
    elif mode=='rcenter':xx,yy=H,H/2
    elif mode=='pr':xx,yy=H,H-p
    elif mode=='qr':xx,yy=H,H-q
    else:raise ValueError
    yname='b' if xx is not H else 'H'
    yw=2 if yname=='b' else 0
    sp=lambda X:ip(Cq.from_dict(X.to_dict()).compose(xx.n/xx.d,u.n,yy.n/yy.d))
    g={key:[sp(x) for x in li] for key,li in m.items()}
    bad=[(key,i) for key,z in g.items() for i,x in enumerate(z) if not x]
    if bad:return None,bad,g,yname,yw
    v=sum(g.values(),[])
    eq=[strip(sp(a),v) for a in rows]
    return eq,[],g,yname,yw
def tofield(P,yw,):
    return CZ.from_dict({(e[1],e[yw],0):c for e,c in P.to_dict().items()})
def project(front,rear,mode,prepared=None):
    print('start',front,rear,mode,flush=True)
    W,bad,mask,name,yw=cut(front,rear,mode,prepared)
    if bad:
        assert (front=='A' and mode=='pcenter' and ('forward_clocks',4) in bad) or (
            rear=='A2' and mode=='rcenter' and ('rear_S_clocks',0) in bad)
        print('literal mode impossible',bad,flush=True)
        return True,0
    P=sorted([q for q in W if q],key=lambda x:x.total_degree())
    assert P
    if P[0].is_constant():
        print('constant row excludes',flush=True);return False,0
    # Any y-independent row already projects, even if a pair resultant vanishes.
    gp=sum(mask.values(),[])
    pure=[x for x in gp if not x.degrees()[yw]]
    Q=[strip(z,pure) for z in P if not z.degrees()[yw]]
    for x in P[1:]:
        if Q and Q[0].is_constant():break
        z=strip(P[0].resultant(x,name),pure)
        if not z:continue
        Q.append(z)
    assert Q
    z0=Q[0]
    for z in Q[1:]:z0=z0.gcd(z)
    ff=z0.factor()[1]
    print('projection profile',[x.total_degree() for x in Q],
          'u factors',[(z.total_degree(),e) for z,e in ff],flush=True)
    if yw==2:assert not ff
    for f,e in ff:
        K=Field(tofield(f,yw))
        eq=[K.trans(tofield(x,yw)) for x in P]
        g=K.joint(eq);assert g
        d0=len(g)-1
        out=[]
        for k,z in mask.items():
            for j,x in enumerate(z):
                d=len(g)-1
                g=K.discard(g,K.trans(tofield(x,yw)))
                if len(g)-1!=d:out.append((k,j,len(g)-1))
                if len(g)==1:break
            if len(g)==1:break
        print('u field',f.total_degree(),e,'joint gcd',d0,'remaining',len(g)-1,'guards',out,flush=True)
        assert len(g)==1 and len(out)==1
        assert out[0] in [('base',0,0),('base',1,0),('forward_legendre',0,0)]
    return False,len(ff)

def main():
    dead=count=0
    for f in ('A','S'):
        for rear in ('A2','A3','S'):
            data=frame(f,rear,'regular')
            for mode in SLICES:
                no,m=project(f,rear,mode,data)
                dead+=int(no);count+=m
    assert (dead,count)==(5,56)
    print('all 36 literal surfaces excluded; five clock collisions, 56 exact irreducible field checks',flush=True)

if __name__=='__main__':main()
