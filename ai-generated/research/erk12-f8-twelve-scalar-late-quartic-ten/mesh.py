"""Exact scalar degree-five scale and true signed endpoint-inclusive quadrature."""
from local import *
from flint import fmpq as Rat, fmpq_poly as Poly, arb, ctx
from fractions import Fraction
import json
ctx.prec=980
Z,O=arb(0),arb(1)
params=['3/5','1/5','5/4','9/10','7/5','-31/40','-1/8','13/40','5/6','-1/2','1/3']
def Q(n,d=1):
    v=Fraction(n)/d
    return Rat(v.numerator,v.denominator)
def A(n,d=1):
    if isinstance(n,arb):return n
    if isinstance(n,Rat):return arb(n)
    return arb(Q(n,d))
def eq(a):
    assert 0 in a and abs(a)<A('1e-100'),a
def nz(a):
    assert 0 not in a,a


def data():
    B=grade4(list(map(Q,params)),Q,lambda x: exact_zero(x),lambda x: exact_live(x))
    y,c,G,P,F,z=B
    X=finish4(B,[(Q(67,100),Q(3,7)),(Q(1),Q(1))],Q,lambda x:exact_zero(x))
    assert local_audit(X,Q)==(31,Q(10429019,1003275000))
    assert list(map(str,y))==['1','3/5','1/5','5/4','9/10','7/5']
    assert z==Q(10429019,1003275000)
    mu=[sum((h*v**j/prod(v-u for u in y if v!=u) for v,h in zip(y,c)),Q(0))
        for j in range(6)]
    J5=[Q(j) for j in [-1,20,-120,300,-330,132]]
    M=[[metric(i+j,Q)for j in range(5)]for i in range(5)]
    Mi=list(zip(*[solve(M,[Q(i==j) for i in range(5)]) for j in range(5)]))
    p=Poly([v*w for v,w in zip(J5,mu)])
    W=[Poly([a*b for a,b in zip(u,mu)]) for u in Mi]
    assert p.degree()==5
    for i in range(6):
        F=sum((w*metric(i+j,Q) for j,w in enumerate(W)),Poly())-Poly([Q(0)]*i+[mu[i]])
        assert F==(Poly() if i<5 else (-p/J5[5]))
    return B,p,W


def exact_zero(a):assert not a,a
def exact_live(a):assert a,a

def mesh():
    B,p,W=data()
    y,c,G,P,F,z=B
    s=json.loads(Path(__file__).with_name('centers.json').read_text())
    d=10**s['scale_digits'];m=int(s['scale'])
    l,h=Q(m,d),Q(m+1,d)
    assert p(l)*p(h)<0
    a=arb(A((l+h)/2),A((h-l)/2))
    nz(ev(p.derivative().coeffs(),a,Z))
    W=[ev(q.coeffs(),a,Z)for q in W]
    nz(W[-1])
    tail=[]
    d=10**s['tail_digits']
    for k in s['tail']:
        l,h=A(int(k),d),A(int(k)+1,d)
        assert ev(W,l,Z)*ev(W,h,Z)<0
        v=arb((l+h)/2,(h-l)/2)
        nz(ev([i*w for i,w in enumerate(W)][1:],v,Z))
        tail.append(v)
    M=[Z,O,*[a*y0 for y0 in y],*tail]
    gap=min(abs(x-t)for x,t in combinations(M,2))
    assert gap>A('.018') and all(0<v<1 for v in M[2:])
    g=[sum((z/(i+1)for i,z in enumerate(nodal(M[:k]+M[k+1:],A))),Z) for k in range(12)]
    b=[v/prod(x-y for j,y in enumerate(M)if j!=i)for i,(v,x)in enumerate(zip(g,M))]
    assert all(A('.025')<abs(v)<A('.53') for v in b)
    C=[v/g[2]for v in g[2:]]
    for u,v in zip(C,c):eq(u-v)
    for j in range(12):eq(dot(b,[x**j for x in M],Z)-O/(j+1))
    print('live real scale quintic and four quartic IVT roots; gaps >.018 and .025<|mass|<.53; all scalar sites interior')
    return B,a,tail,b,C
