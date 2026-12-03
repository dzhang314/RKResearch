"""Original common finite point of the three cubics: coefficient-rank branch and strict diagonal phases."""
import argparse
import json
from functools import reduce
from math import comb, factorial
from pathlib import Path

from flint import fmpz_mpoly_ctx as Ctx,fmpz_poly as Z

HERE=Path(__file__).resolve().parent
C=Ctx.get(('g','x'));g,x=C.gens()
PREV=HERE.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils'/'original.json'


def det(rows):
    a,b,c=rows
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])for i in range(3))


def primitive(p):
    if p==0:return p
    c=p.content()*(1 if p.leading_coefficient()>0 else -1)
    return p//c


def gcd(ps):return primitive(reduce(lambda p,q:p.gcd(q),ps))


def ug(p):
    assert p.degrees()[1]<=0
    return Z([p.to_dict().get((i,0),0) for i in range(p.degrees()[0]+1)])


def norm(p,q):return primitive(ug(p.resultant(q,1)))


def pack(p):return [[list(map(int,m)),int(z)]for m,z in sorted(p.to_dict().items())]


def setup():
    ar=json.loads(PREV.read_text())
    coeff=[[C.from_dict({(i,j):a for (i,j,k),a in table if k==s})for s in range(4)]for table,c,n in ar['forms']]
    pq=[C.from_dict({(i,j):a for (i,j,k),a in table})for table,c,n in ar['projections']]
    h=[(-1)**j*det([r[:j]+r[j+1:]for r in coeff])for j in range(4)]
    z=[2*g*g*x*x*(x-1),-2*g*x*(2*x-1)*(x-2),2*(x-1)**2*(x-2)]
    H=primitive(sum(a*comb(5,k)*(-g)**(5-k)*(40320//factorial(i+k+1))for i,a in enumerate(z)for k in range(6)))
    chi=(x-2)**2*(x*x-4*x+2)-20*g*(x-2)*(x-1)*(x*x-3*x+1)+180*g*g*x*(x-2)*(x-1)**2-840*g**3*x*x*(x-1)**2+1680*g**4*x**4
    k=gcd(h);assert k==primitive(g**2*(3*x-2)*H*chi)
    hs=[q//k for q in h]
    raw=[hs[i]*hs[j]-hs[k]*hs[l]for i,j,k,l in ((0,2,1,1),(0,3,1,2),(1,3,2,2))]
    assert gcd(raw)==g
    polys=[primitive(q//g)for q in raw]
    assert [q.degrees()for q in polys]==[(17,12),(17,12),(16,12)]
    return pq,H,chi,hs,polys


def build():
    pq,H,chi,h,p=setup();X=Z([0,1])
    rr=[norm(h[0],s)for s in h[1:]]
    assert gcd(rr)==X**22
    two=[norm(p[i],p[j])for i,j in ((0,1),(0,2),(1,2))]
    hh=[norm(t,H)for t in pq];ch=[norm(t,chi)for t in pq]
    G72=primitive(gcd(hh)//X**24);G150=primitive(gcd(ch)//X**18)
    assert G72.degree()==72 and G150.degree()==150 and gcd(hh)==X**24*G72 and gcd(ch)==X**18*G150
    G54=gcd(two)//(X**76*G72)
    sq=G54.sqrt();G54=primitive(sq)
    assert G54.degree()==54 and gcd(two)==X**76*G72*G54**2
    dg=[]
    for v in pq:
        n=v.degrees()[1]
        dg.append(Z([sum(z*2**int(j)*3**(int(n)-int(j))for (r,j),z in v.to_dict().items()if r==i)for i in range(v.degrees()[0]+1)]))
    G42=gcd(dg)
    assert G42.degree()==42
    out=[G42,G54,G72,G150]
    for q in out:
        fac=q.factor()[1];assert len(fac)==1 and fac[0][0]==q and fac[0][1]==1
    archive={'covers':{str(v.degree()):list(map(int,v))for v in out},'cofactors':[pack(q)for q in h],
             'hankel':[pack(q)for q in p],'H':pack(H),'chi':pack(chi)}
    return archive,[z.degree()for z in rr],[z.degree()for z in two],[z.degree()for z in hh],[z.degree()for z in ch]


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--emit',action='store_true');args=ap.parse_args()
    ar,r,q,h,c=build()
    out=HERE/'phases.json';s=json.dumps(ar,sort_keys=True,separators=(',',':'))+'\n'
    if args.emit:out.write_text(s)
    else:assert out.read_text()==s
    print('All original 3x4 coefficient cofactors: common primitive g^2 (3x-2) H_{7,3} chi_{4,4}.')
    print('Residual rank-drop x-resultant g-degrees',r,'; exact common g^22, so no strict rank loss off the retained multiplier.')
    print('On coefficient rank three: Hankel x-resultant degrees',q,'; exact common g^76 G54^2 G72.')
    print('Vanishing one-head H: x-resultant degrees',h,'; common g^24 G72. Vanishing quartic chi: degrees',c,'; common g^18 G150.')
    print('Retained line 3x=2 has diagonal cover G42; the independently paid second-singleton feed excludes that line. G42,G54,G72,G150 primitive irreducible over Q.')
    print('Every physical point is covered by G54,G72 or G150 after the feed guard, without deriving a universally vanishing Legendre quartic.')


if __name__=='__main__':
    main()
