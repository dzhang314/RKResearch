"""Original undivided two-triple integral and exact polynomial Bézout certificates."""
from pathlib import Path
from math import gcd,lcm
import json
from flint import fmpz_poly as Z, fmpq_mpoly_ctx as C, fmpq_poly as P
r=Path(__file__).resolve().parent;data=json.loads((r.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils/original.json').read_text())
K=C.get(('g','y'));g,y=K.gens();one=K.constant(1)
def times(a,b):
    w=[K.constant(0)for _ in range(len(a)+len(b)-1)]
    for i,u in enumerate(a):
        for j,v in enumerate(b):w[i+j]+=u*v
    return w
def moments(l,k):return sum(840*p/(1+i+k)for i,p in enumerate(l))
def split(q):
    if not q:return []
    tab=q.to_dict();a,b=q.degrees()
    return [P([tab.get((i,j),0)for i in range(a+1)])for j in range(b+1)]
def nodal(a):
    # base t polynomial of four roots a and three at the opposite end
    b=[one]
    for v in [a,1-g,1-g-g*y,1-g-2*g*y]:b=times(b,[-v,one])
    return [[moments(times(b,[a*a,-2*a,one]),k),-3*moments(times(b,[-a,one]),k),2*moments(b,k)]for k in (0,1)]

import argparse,lzma,hashlib
ap=argparse.ArgumentParser();ap.add_argument('--emit',action='store_true');args=ap.parse_args()
def asZ(p):
    p=P(p);assert p.denom()==1
    return p.numer()
def integral(p):return [asZ(v)for v in split(p)]
def prim(rows):
    c=0
    for p in rows:c=gcd(c,int(p.content()))
    assert c>0
    return c,[q//c for q in rows]
def bareiss(rows):
    A=[list(row)for row in rows];s=1;old=Z([1])
    for k in range(len(A)-1):
        j=next((j for j in range(k,len(A))if A[j][k]),None)
        if j is None:return Z([])
        if j!=k:A[j],A[k]=A[k],A[j];s*=-1
        t=A[k][k]
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                num=t*A[i][j]-A[i][k]*A[k][j]
                quo,rem=divmod(num,old);assert not rem;A[i][j]=quo
        old=t
    return s*A[-1][-1]
def rec(v):return list(map(int,v))
def maxbits(arr):return max(abs(int(a)).bit_length()for p in arr for a in p)
def each(u):
    # The integer m is the previously paid original 8! three-hop contraction, scaled by -4.
    m=integral(-4*sum(n*g**i*u**j*y**k for (i,j,k),n in data['forms'][0][0]))
    q=nodal((3-u)*g);A,B,C0=q[0];R,S,T=q[1]
    # If both quadratic reads vanish at any d then d*(B*T-C0*S)=-(A*T-C0*R)
    # and d^2*(B*T-C0*S)=A*S-B*R, whether or not any coefficient is zero.
    full=(A*T-C0*R)**2-(A*S-B*R)*(B*T-C0*S);c,raw=prim(integral(full))
    assert len(m)==4 and len(raw)==9;z=Z([])
    n=len(m)-1;e=len(raw)-1;N=n+e
    blocks=[(m,j)for j in range(e)]+[(raw,j)for j in range(n)]
    bank=[[(p[i-j]if 0<=i-j<len(p)else z)for p,j in blocks]for i in range(N)]
    cof=[(-1)**j*bareiss([row[:j]+row[j+1:]for row in bank[1:]])for j in range(N)]
    G=z
    for a in cof:G=G.gcd(a)
    U=[a//G for a in cof];assert all(a==b*G for a,b in zip(cof,U))
    V=[sum(a*b for a,b in zip(U,row))for row in bank]
    assert V[0] and not any(V[1:])
    tt=V[0]
    c3=Z([-1,21,-105,105])if u==1 else Z([-1,18,-72,48])
    F0=Z([sum(n*u**j for (i,j,k),n in data['projections'][1][0]if i==z)for z in range(43)])
    f12=next(f for f,e in F0.factor()[1]if f.degree()==12)
    gg=Z([0,1]);o=12 if u==1 else 24
    assert F0*(c3.leading_coefficient()**2*f12.leading_coefficient())==F0.leading_coefficient()*gg**o*c3**2*f12
    ff=c3*f12;gcd_,p,v=P(tt).xgcd(P(ff))
    assert gcd_==1 and p*P(tt)+v*P(ff)==1
    d=lcm(int(p.denom()),int(v.denom()));p=asZ(p*d);v=asZ(v*d)
    assert p*tt+v*ff==d
    print('phase',u,'quadratic spacing elimination bidegree',full.degrees(),'positive integral content',c)
    print('11 original integer coefficient rows; multiplier maximum degree/bits',max(a.degree()for a in U),maxbits(U),'; target degree/bits',tt.degree(),maxbits([tt]))
    print('original target coprime to product of degree-3 and degree-12 factors; integer Bézout scalar bits',d.bit_length())
    return dict(u=u,q=[[[rec(z)for z in integral(v)]for v in a]for a in q],m=list(map(rec,m)),r=list(map(rec,raw)),content=c,
                U=list(map(rec,U[:e])),V=list(map(rec,U[e:])),target=rec(tt),f3=rec(c3),f12=rec(f12),bezout=[rec(p),rec(v),d])
cases=[each(u)for u in (1,2)]
w=(json.dumps(cases,separators=(',',':'))+'\n').encode()
file=r/'witness.json.xz'
if args.emit:file.write_bytes(lzma.compress(w,preset=6))
assert lzma.decompress(file.read_bytes())==w
print('Both exact original witnesses checked without a degree-drop restriction. Decompressed SHA256:',hashlib.sha256(w).hexdigest())
