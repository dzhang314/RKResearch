#!/usr/bin/env python3
"""Direct exact unit checks for front Kappa-zero with rear Z or terminal ghost G."""
from argparse import ArgumentParser
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import lcm
from pathlib import Path
import json
import sys


def context(R):
    sys.path.insert(0, str(R/'strict-sdirk7-eight-real-visible-ghost'))
    gp=R/'strict-sdirk7-visible-ghost-aa-exact-units'/'ghost-bezout.py'
    t=spec_from_file_location('direct_ghost_bezout',gp)
    a=module_from_spec(t)
    t.loader.exec_module(a)
    return a


def profiles(f, r):
    from causal import profile, adv, cross, s, u, v
    h=profile(f,u)
    k=profile('Z',v) if r=='Z' else (1+v,-2-v,s.Integer(1))
    h1,k1=adv(h),adv(k)
    t,l,m=cross(h,k1),cross(h,k1,1),cross(h1,k,1)
    Q=cross(h1,k1)
    P=s.expand(cross(h,k,2)*t*t-(l+m)*cross(h,k,1)*t+l*m*cross(h,k))
    return Q,P


def read_cols(P, r):
    from causal import s, z, u, v
    P=s.rem(P,u*u-2*u-1,u)
    if r=='G':
        P=s.rem(P,v**3-4*v*v-v+2,v)
    P=s.Poly(P,z,v,u,domain=s.QQ)
    C=[[F(0)]*(2 if r=='Z' else 6) for _ in range(P.degree(z)+1)]
    for (i,j,k),q in P.terms():
        C[i][2*j+k]=F(int(q.p),int(q.q))
    return list(map(tuple,C))


def rows(R):
    flow=context(R)
    class NewRings(flow.RationalBasis):
        def mul(self,a,b):
            n=self.dim//2
            g=[[F(0)]*3 for _ in range(2*n-1)]
            for i,j in product(range(self.dim),repeat=2):
                g[i//2+j//2][i%2+j%2]+=a[i]*b[j]
            for row in g:
                row[0]+=row[2]
                row[1]+=2*row[2]
            for i in range(2*n-2,2,-1):
                for j in range(2):
                    g[i-1][j]+=4*g[i][j]
                    g[i-2][j]+=g[i][j]
                    g[i-3][j]-=2*g[i][j]
            return tuple(g[i][j] for i in range(n) for j in range(2))
    for f,r in product('ZA','ZG'):
        K=NewRings(2 if r=='Z' else 6)
        A,B=map(lambda v:read_cols(v,r),profiles(f,r))
        assert (len(A)-1,len(B)-1)==(6,14)
        yield f+r,K,A,B,flow.scales(False)


def generate(R):
    out=[]
    for key,K,A,B,(q,p) in rows(R):
        from certify import bezout
        C,D=bezout(K,A,B)
        C=[[x/q for x in a] for a in C]
        D=[[x/p for x in a] for a in D]
        norm=lcm(*(x.denominator for row in C+D for x in row))
        store=lambda y:[[[int(norm*a[2*i]),int(norm*a[2*i+1])] for i in range(K.dim//2)] for a in y]
        out.append(dict(key=key,norm=norm,qWeight=store(C),pWeight=store(D)))
    return out


def verify(R,data):
    assert len(data)==4
    for (key,K,A,B,(q,p)),d in zip(rows(R),data):
        from certify import plus,times
        assert d['key']==key and d['norm']>0
        read=lambda a,s:[[F(x*s) for t in c for x in t] for c in a]
        C,D=read(d['qWeight'],q),read(d['pWeight'],p)
        assert plus(K,times(K,A,C),times(K,B,D))==[(F(d['norm']),)+K.zero[1:]]
        print(key, '6/14 true polynomial degrees;',len(C),len(D),'cofactor lengths;',
              len(str(d['norm'])),'norm digits')


if __name__=='__main__':
    a=ArgumentParser(__doc__)
    a.add_argument('research',type=Path)
    a.add_argument('data',type=Path)
    a.add_argument('--verify',action='store_true')
    v=a.parse_args()
    if v.verify:
        verify(v.research,json.loads(v.data.read_text()))
    else:
        d=generate(v.research)
        verify(v.research,d)
        v.data.write_text(json.dumps(d,separators=(',',':'))+'\n')
