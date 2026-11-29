"""Real rejection of every nonsingular-width I2(r)=0 branch with u≤9."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import runpy,sys
from flint import fmpq as F,fmpq_poly as P,ctx,arb,arb_poly
from chronology_model import R,r0,build,axis,mul,lin
assert __debug__
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'erk11-quadratic-s-eight-u-nine-live-closure'))
common=runpy.run_path(str(base/'erk11-quadratic-s-eight-u-nine-live-closure'/'replay.py'))
roots,strict_main=common['roots'],common['strict_main']

def main():
    k=R(r0)
    r=(k+150/k-20)/6;y=4-k/10-25/k
    a=6*r*r-16*r+12;E=a-6*y*y;t=(2*a+6*y*(2*r-3))/E
    assert k==15*(r+y)-10
    assert 9*r*r+24*r*y-36*r+15*y*y-40*y+30==0
    raw,lines,mm,Q=build(r,y,t);D,S,T=mm
    assert Q[0]==3*Q[2]*r*r/10 and Q[1]==-6*Q[2]*r/5
    ax=lambda p:axis(p,0)
    z=list(map(ax,raw));assert [p.degree() for p in z]==[88,168,164,204,172,172]
    g=z[1].gcd(z[3]).gcd(z[4]);assert g.degree()==144
    fac=g.factor()[1]
    assert sorted((p.degree(),e) for p,e in fac)==[(2,10),(22,2),(24,1),(28,1),(28,1)]
    quad=P([250,-40,1]);gp={}
    test0,testr,testf=T,D*r*r-S*r+T,D*(3*r/4)**2-S*3*r/4+T
    ctx.prec=768
    for p,e in fac:
        n=p.degree();p=p/p[n]
        if n==2:
            assert p==quad and ax(D.p)%p==0
        else:
            A=P([0,1]);guard=A
            for h in (E,y,r,t,t-1,t-2,4*t-3,D):guard*=ax(h.p)*ax(h.q)
            assert p.gcd(guard)==1
            choices=[name for name,q in (('zero',test0),('r',testr),('f0',testf))
                    if ax(q.p)%p==0 and ax(q.q).gcd(p)==1]
            if n==22:
                assert not choices and all(ax(x.p)%p==0 for line in (lines[0],lines[2]) for x in line)
                choices=['strict']
            assert len(choices)==1
            gp[choices[0]]=p
    assert {j:p.degree() for j,p in gp.items()}=={'zero':24,'f0':28,'r':28,'strict':22}
    print('Exact degree-144 gcd; degree-2 D guard, degree-24 root zero, degree-28 root r, other degree-28 root 3r/4, degree-22 both slopes/coefficients zero.')
    assert len(roots(gp['zero'].numer()))==10
    assert len(roots(gp['r'].numer()))==8
    print('All 18 real repeated-clock widths excluded by exact divisibility on the k line.')
    def ev(a,x):
        z,w=[arb_poly(ax(q).coeffs())(x) for q in (a.p,a.q)]
        assert not w.contains(0)
        return z/w
    widths=roots(gp['f0'].numer());assert len(widths)==6
    for j,k0 in enumerate(widths):
        a=ev(r,k0);b=ev(D,k0);assert not b.contains(0)
        s0=3*a/4;other=ev(S,k0)/b-s0
        assert not (s0-other).contains(0)
        bad=[ev(l,k0)+ev(m,k0)*other for l,m in (lines[0],lines[2])]
        q=next(x for x in bad if not x.contains(0))
        print(f'Forward-vanishing family {j}: other root fails affine '+('+' if q>0 else '-')+'.')
    print('The six complementary chronological orders have exact s=3r/4 and class f=0.')
    widths=roots(gp['strict'].numer());assert len(widths)==8
    counts=Counter()
    for j,k0 in enumerate(widths):
        r1,y1,t1,dd,ss,tt=[ev(v,k0) for v in (r,y,t,D,S,T)]
        assert not dd.contains(0)
        sigma,tau=ss/dd,tt/dd;di=sigma*sigma-4*tau
        assert di>0
        q=arb_poly([ev(v,k0) for v in Q]);v,th=1-t1*y1,1-y1
        for e in (-1,1):
            s=(sigma+e*di.sqrt())/2;u=sigma-s
            zz=[arb(0),r1,s,u,v,th,arb(1)]
            assert all(not (a-b).contains(0) for a,b in combinations(zz,2))
            name,verdict=strict_main(q,zz,t1)
            counts[name]+=1
            print(f'Identically-zero affine family {j}, order {e:+}: {name} {verdict}.')
    assert counts=={'ratio':6,'inertia':10}
    print('All 16 otherwise surviving ordered width boxes strictly rejected (6 ratio, 10 inertia).')

if __name__=='__main__':main()
