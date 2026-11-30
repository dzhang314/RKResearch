"""Scalar pA continuation probe for the exact virtual B6 starter."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-off-reference-virtual-b6'))
from actual_early import *
def step(d,C=I.box):
    x,y,b,a,J4,H=[d[k]for k in ('x','y','d0','d1','j','h')]
    one=C(1);z=C(0);e=C(QF(1,2))
    W=list(map(C,[QF(str(v))for v in co(wm(D,lambda p:sum(v/Q((i+1)*(i+2))for i,v in enumerate(co(p)))))]))
    rr0=[bracket(JP,QF(u,100),QF(v,100),250)for u,v in [(8,9),(26,27),(73,74),(91,92)]]
    rr=[C(u)for u in rr0]
    Ds=[]
    for j in range(2):
        d0=[z]*4
        for i,v in enumerate(rr):
            f=2*(v-e)*v**j/((1-v)*(v-x)*(v-y)*ev(W,v)*ev(deriv(J4),v))
            d0=add(d0,xy(nod([r for k,r in enumerate(rr)if i!=k]),f))
        Ds.append(d0)
    ac,pg=solve_rect([[ev(d,t)for d in Ds]for t in (b,a)],[-ev(J4,b),-ev(J4,a)],2)
    co0=add(J4,add(xy(Ds[0],ac[0]),xy(Ds[1],ac[1])))
    cw,rm=pdiv(co0,nod([b,a]))
    assert all(contains0(v)for v in rm)
    de=cw[1]**2-4*cw[0]
    print('Reference exact 2x2 C4 linear fibre:',[v.show()for v in ac],'quadratic discriminant',de.show(),flush=True)
    if de.sign()<=0:return
    di=de.sqrt()
    d2,d3=[(-cw[1]+sgn*di)/2 for sgn in (-1,1)]
    print('True next two early clocks',[u.show()for u in (d2,d3)],flush=True)
    print('M1 root',(-ac[0]/ac[1]).show(),flush=True)
    return d2,d3,ac,co0
if __name__=='__main__':step(certify())
