#!/usr/bin/env python3
"""Exact symbolic/finite replay of the causal overlapping invariant mask proof."""
from sparse_int import P as Poly,var,sylvester
from fractions import Fraction as F
from itertools import permutations
from math import isqrt,prod
try:
    from flint import nmod_poly,fmpz_mpoly_ctx
except ImportError:
    nmod_poly=fmpz_mpoly_ctx=None

D=[1,-27,225,-825,1485,-1287,429]
PRIMES=(1237,1361,202751,202987)

def synth(f,x):
    r=[f[-1]]
    for g in reversed(f[1:-1]):r.append(g+x*r[-1])
    return r[::-1]

def at(f,x):
    y=0
    for c in reversed(f):y=y*x+c
    return y

def linrem(f,x):
    return f[0]+x*synth(f,x)[0]

def primitive(f,x):
    return x*at([c/F(j+1) for j,c in enumerate(f)],x)

B=F(7,15)
f=[0,-2*B,2+3*B,-(3+B),1]
assert primitive(f,F(1))==0
assert primitive([0,-2*F(1,4),2+3*F(1,4),-(3+F(1,4)),1],F(1))==F(13,240)
Gb=-primitive(f,B)
assert Gb==F(87808,3796875)

def small(p,roots):
    def loc(q):return q.numerator*pow(q.denominator,-1,p)%p
    k,Bp=loc(Gb),loc(B)
    vs=[]
    for a,b in permutations(roots,2):
        q=synth(synth(D,a),b)
        assert linrem(D,a)%p==linrem(synth(D,a),b)%p==0
        xp,xpp=2*a,Bp*a
        values=(at(D,xp)%p,at(D,xpp)%p,(k*at(q,xp)+loc(F(32,225))*at(q,xpp))%p)
        assert all(values),(p,a,b)
        if nmod_poly is not None:
            pol=nmod_poly(D,p)
            X=nmod_poly([0,1],p)
            Q,R=divmod(pol,(X-a)*(X-b))
            assert R.is_zero() and [int(x) for x in Q.coeffs()]==[z%p for z in q]
            assert values==(int(pol(xp)),int(pol(xpp)),(k*int(Q(xp))+loc(F(32,225))*int(Q(xpp)))%p)
        vs.append(values)
    shapes=[]
    for a in roots:
        for t in roots:
            z=2*a
            k=(35*z**3-60*z*z*t+30*z*t*t-4*t**3)%p
            assert k,(p,a,t)
            shapes.append(k)
    return tuple(prod(row)%p for row in zip(*vs))+(prod(shapes)%p,)

s,t,a,b=map(var,range(4))
one=Poly(1);zero=Poly(0)
J=synth([Poly(c) for c in D],b) # (X-a)P0, on genuine fixed a,b.
d=(s-7)*(s-6)*(s-5)
q=[24*t**3,36*(s-5)*t*t,12*(s-6)*(s-5)*t,d]
f=[zero,6*t*t,6*(s-4)*t,(s-4)*(s-5)]
E=-s*(s-7)*(s-2)*(s-1)
def pseudorem(g,h):
    v=g[:];h0=h[-1]
    steps=len(v)-len(h)+1
    for j in range(steps-1,-1,-1):
        c=v[j+len(h)-1]
        v=[x*h0 for x in v]
        for k,b in enumerate(h):v[j+k]-=c*b
    assert not any(v[len(h)-1:])
    return v[:len(h)-1]

A=2*a
QA,QB=at(q,A),at(q,b)
R,W=pseudorem(J,q),pseudorem(f,q)
H0=t**3*E*at(J,A)-12*at(J,t)*at(f,A)
H=[t**3*E*r-12*at(J,t)*d*d*w for r,w in zip(R,W)]
M=[R[i]*W[j]-R[j]*W[i] for i,j in ((0,1),(0,2),(1,2))]

def degf(g):
    return [g.deg(i) for i in range(4)]

def constants():
    ck=fmpz_mpoly_ctx.get(('s','t','a','b')) if fmpz_mpoly_ctx is not None else None
    def res(F,G):
        H=sylvester(F,G)
        if ck is not None:
            assert H.d==ck.from_dict(F.d).resultant(ck.from_dict(G.d),1).to_dict()
        return H
    RH0=res(QA,H0)
    raw={
      'regular':[RH0,*[res(QA,h) for h in H]],
      'inside':[res(QA,QB), RH0],
      'endpoint':[g.subvar(1,3) for g in (QA,*M)]
    }
    out={}
    records={}
    for tag,fs in raw.items():
        row=[]
        out[tag]=[]
        for h in fs:
            assert h and h.deg(1)==0
            e=[]
            z=h
            for j in range(8):
                k=0
                while True:
                    zz,rr=z.linear_div(0,j)
                    if rr:break
                    z=zz;k+=1
                    assert z
                e.append(k)
            row.append((h.deg(0),tuple(e),z.deg(0),len(h.d)))
            out[tag].append(z)
        records[tag]=row
        print(tag,row,flush=True)
    assert records=={
        'regular':[(21,(0,2,3,1,0,1,0,2),12,2992),(48,(0,0,0,0,0,12,8,7),21,6562),
                   (48,(0,0,0,0,0,11,7,6),24,6168),(48,(0,0,0,0,0,10,9,5),24,5853)],
        'inside':[(9,(0,0,0,0,0,3,2,1),3,100),(21,(0,2,3,1,0,1,0,2),12,2992)],
        'endpoint':[(3,(0,0,0,0,0,0,0,0),3,10),(12,(0,0,0,0,0,3,2,2),5,78),
                    (13,(0,0,0,0,1,3,2,2),5,84),(13,(0,0,0,1,0,3,2,2),5,70)]
    }
    return out,records

def trim(f):
    while f and not f[-1]:f.pop()
    return f
def rem(f,g,p):
    f=f[:];i=pow(g[-1],-1,p)
    for k in range(len(f)-len(g),-1,-1):
        q=f[k+len(g)-1]*i%p
        for j,b in enumerate(g):f[k+j]=(f[k+j]-q*b)%p
    return trim(f[:len(g)-1])
def gcd(f,g,p):
    while g:f,g=g,rem(f,g,p)
    assert f
    return [(x*pow(f[-1],-1,p))%p for x in f]
def modcheck(p,out):
    assert p>7 and 429%p and all(p%k for k in range(2,isqrt(p)+1))
    roots=[j for j in range(p) if at(D,j)%p==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    short=small(p,roots)
    assert short=={1237:(233,615,960,1109),1361:(105,879,610,1098),
                   202751:(180564,130113,14738,77399),202987:(83393,123368,173872,198121)}[p]
    products={name:[1]*len(fs) for name,fs in out.items()}
    for aa,bb in permutations(roots,2):
        for name,fs in out.items():
            ls=[f.specialize(aa,bb,p) for f in fs]
            assert all(f[-1] for f in ls)
            g=ls[0]
            for f in ls[1:]:g=gcd(g,f,p)
            assert g==[1],(p,aa,bb,name,g)
            for k,h in enumerate(ls):products[name][k]=products[name][k]*h[-1]%p
            if nmod_poly is not None:
                g=nmod_poly(ls[0],p)
                for h in ls[1:]:g=g.gcd(nmod_poly(h,p))
                assert not g.is_zero() and g.degree()==0
    print(p,"small fixed products",short,"30 pairs in three reduced templates; leading products",products)
    return short,products

if __name__=='__main__':
    polys,recs=constants()
    for p in PRIMES:modcheck(p,polys)
    print("Independent exact integer sparse determinants and finite Euclid"
          +(" agree with FLINT." if nmod_poly is not None else " verified."))
