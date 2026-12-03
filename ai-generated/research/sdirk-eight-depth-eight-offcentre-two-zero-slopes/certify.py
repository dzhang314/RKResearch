"""Every original G54/G72 point has D=0; positive characteristic only bounds numerator ranks."""
import argparse
import json
from pathlib import Path
from math import factorial
from flint import fmpq,fmpq_poly as Q,fmpz_mpoly_ctx as Ctx,nmod_poly as N
from field import Field,Ring

R=Path(__file__).resolve().parent;HOME=R.parent
phase=json.loads((HOME/'sdirk-eight-depth-eight-offcentre-common-cubic-phases'/'phases.json').read_text())
rank=json.loads((HOME/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils'/'original.json').read_text())
coordinates=json.loads((R/'short-coordinates.json').read_text())


def raw_two_hops():
    k=Ctx.get(('g','x','y'));g,x,y=k.gens()
    def head(t):return [2*g*g*t*t*(t-1),-2*g*t*(2*t-1)*(t-2),2*(t-1)**2*(t-2)]
    f=head(x)
    for shift in range(2):
        q=[k.constant(0)]*(len(f)+1)
        for i,c in enumerate(f):q[i]-=g*c;q[i+1]+=c
        f=q
    h=sum(a*b*(40320//factorial(i+j+1))for i,a in enumerate(f)for j,b in enumerate(head(y)))
    return [[list(map(int,m)),int(z)]for m,z in h.to_dict().items()]


def modcap(d,p,r):
    deg=2 if d==54 else 1
    G=N(phase['covers'][str(d)],p);assert G.degree()==d and not G(r) and G.derivative()(r)
    def row(table,n):
        z=[0]*(n+1)
        for (i,j,k),c in table:z[j]=(z[j]+c*pow(r,i,p))%p
        return N(z,p)
    a,b=[row(table,n)for (table,c,u),n in zip(rank['projections'],(18,36))]
    assert a.degree()==18 and b.degree()==36
    h=a.gcd(b);assert h.degree()==deg and h.gcd(h.derivative()).degree()==0
    return [int(v)for v in h]


def run(d):
    n=2 if d==54 else 1
    a=Field(phase['covers'][str(d)]);co=coordinates[str(d)];h=[Q([fmpq(z,w)for z,w in co[k*d:(k+1)*d]])for k in range(n)]+[Q(1)]
    assert len(co)==n*d
    for table,c,u in rank['projections']:
        assert not a.rem(a.source([[[i,j],v]for (i,j,k),v in table]),h)
    caps=([(37,20),(71,64)]if d==54 else[(41,2),(43,40)])
    print('degree',d,'complete monic short divisor degree',n,'; independent full-degree residue gcds',[(p,g,modcap(d,p,g))for p,g in caps])
    ring=Ring(a,h);m,j,l=[ring.ycoeff(t)for t,c,u in rank['forms']]
    e,f=ring.sublin(m,j)
    assert len(a.gcd(h,f))==1
    finv=ring.inv(f);assert ring.mul(f,finv)==[Q(1)]
    y=ring.mul(ring.neg(e),finv)
    assert not ring.eval(m,y) and not ring.eval(j,y) and not ring.eval(l,y)
    D=ring.ycoeff(raw_two_hops())
    ans=ring.eval(D,y);assert not ans
    print('degree',d,'the M,J common-root linear coefficient is a unit; M,J,L and original two-hop D have exact zero remainder on the whole short algebra.')
    return [[[int(z.numerator),int(z.denominator)]for z in v]for v in y]


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--emit',action='store_true');args=ap.parse_args()
    ys={str(d):run(d)for d in (54,72)}
    out=R/'long-coordinates.json';s=json.dumps(ys,sort_keys=True,separators=(',',':'))+'\n'
    if args.emit:out.write_text(s)
    else:assert out.read_text()==s
    print('No originally nonzero D on either complete number field. No integrality or modular nonvanishing of the physical D was assumed.')


if __name__=='__main__':main()
