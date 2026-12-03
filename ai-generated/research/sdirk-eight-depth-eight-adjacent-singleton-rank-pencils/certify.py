"""Original three same-opposite-ratio cubics obtained on the two singleton coordinates."""
import argparse
import json
from math import factorial
from pathlib import Path

from flint import fmpz_mpoly_ctx as Ctx,fmpz_poly as Z

C=Ctx.get(('g','x','y'));g,x,y=C.gens();one=C.constant(1);zero=C.constant(0)


def step(f,mark):
    h=[zero]*(len(f)+1)
    for i,a in enumerate(f):
        if mark is None:h[i]-=g*a;h[i+1]+=a
        else:h[i]-=mark*a;h[i+1]+=(i+1)*a
    return h


def classic(u):
    out=[]
    for early,late in ((False,False),(True,False),(True,True)):
        q=[one]
        for t in [None,g*(1+u) if early else None,g*(1+2*u) if late else None]:q=step(q,t)
        out.append(q)
    return out


def head(u):
    return [2*g**2*u**2*(u-1),-2*g*u*(2*u-1)*(u-2),2*(u-1)**2*(u-2)]


def sandwich(f,q):
    return sum(a*b*(40320//factorial(i+j+1)) for i,a in enumerate(f) for j,b in enumerate(q))


def det(rows):
    a,b,c=rows
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))


def primitive(p):
    n=int(min(i for (i,j,k) in p.to_dict()))
    c=int(p.content())*(1 if p.leading_coefficient()>0 else -1)
    q=p//(c*g**n)
    assert p==c*g**n*q
    return q,c,n


def pack(p):
    return [[list(map(int,m)),int(c)] for m,c in sorted(p.to_dict().items())]


def sections(p,v):
    return Z([sum(int(z)*v**int(j) for (r,j,k),z in p.to_dict().items() if r==i) for i in range(p.degrees()[0]+1)])


def build():
    P,Q=classic(x),classic(y)
    f=head(x);u=step(f,None);w=step(u,None)
    m=sandwich(step(w,None),head(y))
    j=det([[sandwich(step(f,None),q) for f in P]for q in Q])
    l=det([[sandwich(f,q) for f in (u,w,step(u,0))]for q in Q])
    return [primitive(p)for p in (m,j,l)]


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--emit',action='store_true');args=ap.parse_args()
    forms=build();m,j,l=[t[0]for t in forms]
    swap=lambda f:C.from_dict({(i,k,j):z for (i,j,k),z in f.to_dict().items()})
    assert m==swap(m) and j==swap(j)
    assert [p.degrees() for p in (m,j,l)]==[(7,3,3),(9,3,3),(9,9,3)]
    res=[primitive(m.resultant(t,2))for t in (j,l)]
    for (p,c,n),b in zip(res,(18,36)):
        assert n==2 and p.degrees()==(42,b,0)
        assert sections(p,0).gcd(sections(p,1)).degree()==0
    # The two g,x operands do not share a component, including a component depending only on g.
    assert res[0][0].gcd(res[1][0])==1
    archive={'forms':[[pack(p),c,n] for p,c,n in forms], 'projections':[[pack(p),c,n] for p,c,n in res]}
    s=json.dumps(archive,sort_keys=True,separators=(',',':'))+'\n';f=Path(__file__).with_name('original.json')
    if args.emit:f.write_text(s)
    else:assert f.read_text()==s
    print('original M, J, L tridegrees',[p.degrees()for p in (m,j,l)],'; raw g-powers',[q[2]for q in forms],'; M and J exactly symmetric in the opening ratios.')
    print('padded shared-y resultants: g^2 times primitive (42,18) and (42,36), respectively, without omitting any x factor or assuming coefficient rank three.')
    print('both pairs of x=0,1 sections coprime over Q[g]; bivariate primitive projection gcd 1. At most 18 distinct ordered ratio pairs per nonzero diagonal across the off-centre orientations.')


if __name__=='__main__':
    main()
