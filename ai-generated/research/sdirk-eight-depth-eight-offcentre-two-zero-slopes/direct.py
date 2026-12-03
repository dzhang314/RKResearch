"""Independent literal evaluation in quadratic-pair coordinates, plus complete modular rank controls."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import json
from flint import fmpq_poly as Q,fmpq,nmod_poly as N

R=Path(__file__).resolve().parent;DATA=R.parent
rank=json.loads((DATA/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils'/'original.json').read_text())
phase=json.loads((DATA/'sdirk-eight-depth-eight-offcentre-common-cubic-phases'/'phases.json').read_text())
xs=json.loads((R/'short-coordinates.json').read_text());ys=json.loads((R/'long-coordinates.json').read_text())

def run(d,places):
    dim=2 if d==54 else 1
    u=Q(phase['covers'][str(d)]);u/=u.leading_coefficient()
    co=xs[str(d)]
    h=[Q([fmpq(*r)for r in co[i*d:(i+1)*d]]) for i in range(dim)]
    zero=(Q(0),Q(0));one=(Q(1),Q(0));g=(Q([0,1]),Q(0));x=(Q(0),Q(1))if dim==2 else(-h[0],Q(0))
    y=tuple([Q([fmpq(*r)for r in c])for c in ys[str(d)]]+[Q(0)]*(2-len(ys[str(d)])))
    add=lambda a,b:(a[0]+b[0],a[1]+b[1]);sc=lambda a,z:(a[0]*z,a[1]*z)
    def mul(v,w):
        a,b=v;c,e=w;k=(b*e)%u
        if dim==1:assert not b and not e;return (a*c%u,Q(0))
        return ((a*c-k*h[0])%u,(a*e+b*c-k*h[1])%u)
    def powtab(t,n):
        z=[one]
        for _ in range(n):z.append(mul(z[-1],t))
        return z
    pg,px,py=powtab(g,42),powtab(x,36),powtab(y,3)
    def read(rows):
        # Accumulate the g-polynomial of each x,y monomial first.
        a={}
        for(i,j,k),z in rows:a[j,k]=add(a.get((j,k),zero),sc(pg[i],z))
        val=zero
        for(j,k),t in a.items():val=add(val,mul(t,mul(px[j],py[k])))
        return val
    for table,c,n in rank['projections']+rank['forms']:assert read(table)==zero
    def shift(v,z):return add(v,sc(one,z))
    def head(t):
        return [sc(mul(mul(pg[2],mul(t,t)),shift(t,-1)),2),sc(mul(mul(g,t),mul(shift(sc(t,2),-1),shift(t,-2))),-2),mul(mul(shift(t,-1),shift(t,-1)),shift(t,-2))]
    f=head(x)
    for i in range(2):
        q=[zero]*(len(f)+1)
        for j,z in enumerate(f):
            q[j]=add(q[j],sc(mul(g,z),-1));q[j+1]=add(q[j+1],sc(z,fmpq(1,j+1)))
        f=q
    total=zero
    for i,c in enumerate(f):
        for j,w in enumerate(head(y)):
            total=add(total,sc(mul(c,w),fmpq(40320*factorial(i)*factorial(j),factorial(i+j+1))))
    assert total==zero
    for p,r in places:
        # Independent comparison on the whole residue x-fibre of our monic factor.
        assert all(b%p for a,b in co)
        def image(z):
            return sum(int(F(int(t.numerator),int(t.denominator)).numerator)*pow(int(t.denominator),-1,p)*pow(r,i,p)for i,t in enumerate(z))%p
        hbar=N([image(v)for v in h]+[1],p);rr=hbar.roots()
        assert len(rr)==dim and all(e==1 for x,e in rr)
        for xx,e in rr:
            a=[]
            for tb,c,n in rank['forms']:
                v=[0]*4
                for(i,j,k),z in tb:v[k]=(v[k]+pow(r,i,p)*pow(int(xx),j,p)*z)%p
                a.append(N(v,p))
            assert a[0].degree()==(3 if dim==2 else 2) and a[1].degree()==3 and a[0].gcd(a[1]).degree()==1
    print('degree',d,'two independent complete places and all short-root residue embeddings: no second common M,J root; checked original P,S,M,J,L and two-hop beta integral in the complete quotient.')

if __name__=='__main__':
    run(54,[(37,20),(79,34)]);run(72,[(41,2),(43,40)])
    print('The degree-54 and degree-72 diagonal phases are impossible for nonzero physical D; no numerical embedding or selected quadratic short root.')
