#!/usr/bin/env python3
"""Four direct singular-front exact subfibres: rear A literal stride 1 or 2."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from math import lcm
from argparse import ArgumentParser
import json
import sys
import sympy as s

GS=(5040*36*4,5040**3*36*4**3,5040*6*4)
N=420
e=s.sqrt(2)
K=s.QQ.algebraic_field(e)


def read_context(root):
    sys.path.insert(0,str(root/'strict-sdirk7-eight-real-visible-ghost'))
    from causal import z,u,v,profile,adv,cross
    return z,u,v,profile,adv,cross


def integral_scale(ctx, front, stride):
    z,u,v,profile,adv,cross=ctx
    H,B=profile(front,u),profile('A',v)
    H1,B1=adv(H),adv(B)
    ss=lambda i:cross(H,B,i)
    T,L,M=cross(H,B1),cross(H,B1,1),cross(H1,B,1)
    Q=cross(H1,B1)
    P=s.expand(ss(2)*T*T-(L+M)*ss(1)*T+L*M*ss(0))
    def pol(x):return s.Poly(s.sympify(x).subs({u:1+e,v:stride}),z,domain=K)
    qs,ps=pol(GS[0]*Q),pol(GS[1]*P)
    ts,ls,ms=[pol(GS[2]*x) for x in (T,L,M)]
    zz=pol(z);one=pol(s.Integer(1));zero=pol(s.Integer(0))
    # Keep physical coordinates 2,3,4,6,7,8.  Coordinate 5 is
    # supplied by the exact repeated-label equation below.
    retained=[ts*pol(1+u),ts*pol(3-u if front=='Z' else 1+2*u),zz*ls,
              ts*(zz-1-2*stride),ts*(zz-1-stride),ts*(zz-1)]
    expected=retained[-2] if stride==1 else retained[-1]
    delta=zz*ms-expected
    node=[one]
    for x in retained:
        nxt=[zero]+node
        for i,f in enumerate(node):nxt[i]-=f*x
        node=nxt
    y=zz*ts
    I=sum((f*y**i*(N//(i+1)) for i,f in enumerate(node)),zero)
    assert (len(node), I.degree())==(7,I.degree()) and I!=0
    return qs,ps,delta,I,pol


def coefficients(F):
    """Ascending z coefficient columns, each [constant,u], with u=1+sqrt2."""
    u=s.Symbol('u')
    out=[]
    for j in range(F.degree()+1) if F else ():
        x=s.Poly(s.expand(F.nth(j).subs(e,u-1)),u,domain=s.QQ)
        assert x.degree()<=1
        out.append(tuple(x.nth(k) for k in range(2)))
    return out


def clear(*polynomials):
    rows=[coefficients(p) for p in polynomials]
    n=lcm(*(int(x.q) for y in rows for a in y for x in a))
    return n,[[[int(n*c) for c in a] for a in y] for y in rows]


def produce(ctx,front,stride):
    q,p,r,I,pol=integral_scale(ctx,front,stride)
    x,y,m=q.gcdex(p)
    d=int(stride==1)
    assert m.degree()==4+d and m.nth(d)!=0 and all(m.nth(i)==0 for i in range(d))
    z=ctx[0]
    f=pol(m.as_expr()/z**d)
    assert f.degree()==4
    e,[fcols]=clear(f)
    f=e*f
    x,y=e*x,e*y
    assert q*x+p*y==f*pol(z**d)
    h,rem=r.div(f)
    assert not rem
    U,V,g=f.gcdex(I)
    assert g==1 and U*f+V*I==1
    qc,(xa,ya)=clear(x,y)
    rc,[hcols]=clear(h)
    nc,(Ua,Va)=clear(U,V)
    return dict(front=front,stride=stride,drop=d,quartic=fcols,
         contactScale=qc,qWeight=xa,pWeight=ya,repeatScale=rc,repeatQuot=hcols,
         meanScale=nc,quarticWeight=Ua,meanWeight=Va)


def verify(ctx,ds):
    z,u=ctx[:2]
    assert [(a['front'],a['stride']) for a in ds]==list(product('ZA',(1,2)))
    for d in ds:
        front,stride=d['front'],d['stride']
        q,p,r,I,pol=integral_scale(ctx,front,stride)
        sqrt2 = K.from_sympy(e)
        restore=lambda x:s.Poly.from_dict({(i,):K.convert(a+b)+K.convert(b)*sqrt2
                         for i,(a,b) in enumerate(x)}, z, domain=K)
        f=restore(d['quartic'])
        n,rr,m=[d[k] for k in ('contactScale','repeatScale','meanScale')]
        assert all(isinstance(v,int) and v>0 for v in (n,rr,m))
        assert f.degree()==4 and d['drop']==int(stride==1)
        assert q*restore(d['qWeight'])+p*restore(d['pWeight'])==n*pol(z**d['drop'])*f
        assert rr*r==f*restore(d['repeatQuot'])
        assert f*restore(d['quarticWeight'])+I*restore(d['meanWeight'])==pol(s.Integer(m))
        print(front+'A','literal v=',stride,'contact degrees',q.degree(),p.degree(),
              'drop',d['drop'],'quartic=4, exact repeated-label and mean gates, mean norm digits',len(str(m)),
              flush=True)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('research',type=Path)
    p.add_argument('data',type=Path)
    p.add_argument('--generate',action='store_true')
    a=p.parse_args()
    c=read_context(a.research.resolve())
    if a.generate:
        ds=[produce(c,k,v) for k,v in product('ZA',(1,2))]
        a.data.write_text(json.dumps(ds,separators=(',',':'))+'\n')
    else: ds=json.loads(a.data.read_text())
    verify(c,ds)

