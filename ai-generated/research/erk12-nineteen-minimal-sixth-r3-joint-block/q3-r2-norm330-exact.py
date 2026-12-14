"""Integer reconstruction of the no-origin four-score norm; Python standard library."""
from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import argparse
import gzip
import hashlib
import io
import json
from time import monotonic

D = 330
a = 1716
p = 400009
J6 = [1,-48,540,-2400,4950,-4752,1716]
J5 = [1,-35,280,-840,1050,-462]
B = a**D * (244 * 5**6)**180
assert all(p % d for d in range(2,isqrt(p)+1))
assert max(abs(c)+abs(d) for c,d in zip(J6[:-1],J5)) == 6000
assert 1*1716+6000 < 5*1716
RAW_SHA256 = "7384dba1d01cce8f68d5c7653ce6bea4c24d7d2f86364fe8477ba6a70102f410"
SAMPLE_SHA256 = "c0f95f2de3f149beb032792070ae20d33653cabcbe62239d1fef13ac972eb462"
K = 1
while p**K <= 2*B: K += 1
M = p**K
assert K == 403 and p**(K-1) <= 2*B < M

def ev(coeffs,x,m):
    a = 0
    for c in reversed(coeffs): a = (a*x+c)%m
    return a

def split_points():
    fibers = defaultdict(list)
    for y in range(p):
        f,g = ev(J6,y,p),ev(J5,y,p)
        if g: fibers[-f*pow(g,-1,p)%p].append(y)
        else: assert f
    chosen = sorted((T,roots) for T,roots in fibers.items() if len(roots) == 6)
    assert len(chosen) == 570
    return chosen[:D+5]

def stages(k):
    e = 1
    while e < k:
        e = min(e*2,k)
        yield p**e
chain = tuple(stages(K))

def lift(T,roots):
    poly = [r+T*s for r,s in zip(J6,J5+[0])]
    derivative = [i*u for i,u in enumerate(poly)][1:]
    out = []
    for x in roots:
        for m in chain:
            f,g = ev(poly,x,m),ev(derivative,x,m)
            x = (x-f*pow(g,-1,m))%m
        assert ev(poly,x,M) == 0 and x%p in roots
        out.append(x)
    assert sorted(x%p for x in out) == sorted(roots)
    return out

def norm(roots,m):
    squares=[x*x%m for x in roots]
    cubes=[x2*x%m for x2,x in zip(squares,roots)]
    result=1
    for i,j in combinations(range(6),2):
        t,u=roots[i],roots[j]
        A=(t+u)%m
        B=t*u%m
        A2=A*A%m
        AB=A*B%m
        A3=A2*A%m
        A2B=A2*B%m
        B2=B*B%m
        AB2=A*B2%m
        cc0a=-4*AB2%m
        cc0b=14*(A2B-2*B2)%m
        cc0c=-10*AB%m
        cc1a=(-15*A2B+48*B2)%m
        cc1b=(3*A3-18*AB)%m
        cc1c=(-5*A2+40*B)%m
        cc2a=(2*A2B-12*B2)%m
        cc2b=(-2*A3+18*AB)%m
        cc2c=(4*A2-32*B)%m
        rem=[l for l in range(6) if l not in (i,j)]
        for k in rem:
            w,w2,w3 = roots[k],squares[k],cubes[k]
            c0=(cc0a*w+cc0b*w2+cc0c*w3)%m
            c1=(2*AB2+cc1a*w+cc1b*w2+cc1c*w3)%m
            c2=(cc2a+cc2b*w+cc2c*w2)%m
            for l in rem:
                if l==k:continue
                x=roots[l]
                r=((c2*x+c1)*x+c0)%m
                result=result*r%m
    return result

def interpolate(nodes,values):
    # Compute product of (X-x), then individual synthetic quotients.
    poly=[1]
    for x in nodes:
        poly=[(r-x*s)%M for r,s in zip([0]+poly,poly+[0])]
    out = [0]*len(nodes)
    for x,y in zip(nodes,values):
        q=[1]*len(nodes)
        for j in range(len(q)-2,-1,-1):
            q[j]=(poly[j+1]+x*q[j+1])%M
        assert (poly[0]+x*q[0])%M==0
        mul=y*pow(ev(q,x,M),-1,M)%M
        out=[(u+mul*v)%M for u,v in zip(out,q)]
    return out

def main(outpath=None):
    start=monotonic()
    pts=split_points()
    pts_hash=hashlib.sha256(json.dumps(pts,separators=(',',':')).encode()).hexdigest()
    assert pts_hash == SAMPLE_SHA256
    print(f'prime {p}, exponent {K}, {D+1}+4 split points, sample hash {pts_hash}',flush=True)
    print(f'height digits {len(str(B))}; modulus digits {len(str(M))}',flush=True)
    vals=[]
    scale=pow(a,D,M)
    for j,(T,roots) in enumerate(pts,1):
        vals.append(norm(lift(T,roots),M)*scale%M)
        if j%32==0:print(j,round(monotonic()-start,1),flush=True)
    coeff=interpolate([T for T,_ in pts[:D+1]],vals[:D+1])
    coeff=[v if v<=M//2 else v-M for v in coeff]
    assert all(abs(v)<=B for v in coeff) and coeff[-1]
    assert all(ev(coeff,T,M)==v for (T,_),v in zip(pts,vals))
    # Independent nonzero tau=0 receipt from the split mod 40849.
    roots0=[10540,20031,30959,32165,32431,40415]
    assert all(ev(J6,t,40849)==0 for t in roots0)
    assert norm(roots0,40849)==25755
    assert coeff[0]%40849==norm(roots0,40849)*pow(a,D,40849)%40849
    content=gcd(*coeff)
    primitive=[c//content for c in coeff]
    data={'prime':p,'exponent':K,'scale':a**D,'content':content,
          'primitive_coefficients_ascending':primitive,'interpolation_nodes':[T for T,_ in pts],
          'sample_sha256':pts_hash,'independent_mod40849_value':25755}
    encoded=(json.dumps(data,separators=(",",":"))+chr(10)).encode()
    assert hashlib.sha256(encoded).hexdigest() == RAW_SHA256
    if outpath is not None:
        if outpath.suffix == ".gz":
            encoded = deterministic_gzip(encoded)
        outpath.write_bytes(encoded)
    print(f'degree {len(coeff)-1}, content digits {len(str(content))}, primitive max digits '
          f'{len(str(max(abs(v) for v in primitive)))}, raw SHA256 {RAW_SHA256}, '
          f'{round(monotonic()-start,1)} s',flush=True)

def deterministic_gzip(data):
    stream=io.BytesIO()
    with gzip.GzipFile(filename="",mode="wb",fileobj=stream,mtime=0,compresslevel=9) as handle:
        handle.write(data)
    return stream.getvalue()

def artifact():
    raw=gzip.decompress(Path(__file__).with_name('q3-r2-norm330-coeffs.json.gz').read_bytes())
    assert hashlib.sha256(raw).hexdigest()==RAW_SHA256
    coeff=json.loads(raw)['primitive_coefficients_ascending']
    assert len(coeff)==D+1 and gcd(*coeff)==1
    return coeff

def verify_irreducible(coeff):
    from sympy.polys.domains import ZZ
    from sympy.polys.galoistools import gf_factor, gf_irreducible_p, gf_mul
    cases=[(17,[4,24,33,130,139]),(19,[14,19,49,248]),(23,[2,3,6,19,20,52,228])]
    allowed=set(range(D+1))
    for prime,wanted in cases:
        ap=[c%prime for c in reversed(coeff)]
        assert ap[0] and all(prime%d for d in range(2,isqrt(prime)+1))
        lead,terms=gf_factor(ap,prime,ZZ)
        assert sorted((len(f)-1,e) for f,e in terms)==[(degree,1) for degree in wanted]
        product,sums=[lead],{0}
        for f,e in terms:
            assert f[0]==1 and gf_irreducible_p(f,prime,ZZ)
            product=gf_mul(product,f,prime,ZZ)
            sums|={s+len(f)-1 for s in tuple(sums)}
        assert product==ap
        allowed&=sums
        print(prime,wanted,'common degrees:',sorted(allowed),flush=True)
    assert allowed=={0,D}
    print('No proper rational factor degree.')

def verify_real_boxes(coeff):
    from fractions import Fraction
    import sympy as s
    t=s.Symbol('T')
    polynomial=s.Poly.from_list(coeff[::-1],gens=t,domain=s.ZZ)
    # The integer VAS bound uses floor(log_2 n). Avoid the stock
    # integer-domain implementation's floating logarithm.
    from sympy.polys.domains import ZZ
    original_log=ZZ.log
    def exact_log(n,base):
        assert base==2 and n>0 and n==int(n)
        return int(n).bit_length()-1
    ZZ.log=exact_log
    try:
        isolated=polynomial.intervals(fast=True,eps=s.Rational(1,10**5))
    finally:
        ZZ.log=original_log
    assert len(isolated)==80 and all(mult==1 for _,mult in isolated)
    assert all(a<b for (a,b),_ in isolated)
    assert all(left[0][1]<right[0][0] for left,right in zip(isolated,isolated[1:]))

    def sign_at(x):
        n,d=x.numerator,x.denominator
        h=coeff[-1]
        power=d
        for c in reversed(coeff[:-1]):
            h=h*n+c*power
            power*=d
        return (h>0)-(h<0)
    raw=json.loads(Path(__file__).with_name('q3-r2-norm330-real-boxes.json').read_text())
    boxes=[tuple(Fraction(*endpoint) for endpoint in box) for box in raw]
    assert len(boxes)==len(isolated)
    assert all(a<b and sign_at(a)*sign_at(b)==-1 for a,b in boxes)
    assert all(left[1]<right[0] for left,right in zip(boxes,boxes[1:]))
    print('Exactly 80 distinct real roots; 80 checked disjoint rational brackets.',flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,help='Optional exact JSON artifact; suffix .gz requests deterministic gzip.')
    parser.add_argument('--verify',action='store_true',help='Check the pinned artifact and its degree-factor certificate.')
    parser.add_argument('--isolate',action='store_true',help='Count real roots by exact isolation and check the stored brackets.')
    args=parser.parse_args()
    if args.verify or args.isolate:
        if args.output:
            parser.error('--output is only for the reconstruction run')
        coeff=artifact()
        if args.verify: verify_irreducible(coeff)
        if args.isolate: verify_real_boxes(coeff)
    else:
        main(args.output)
