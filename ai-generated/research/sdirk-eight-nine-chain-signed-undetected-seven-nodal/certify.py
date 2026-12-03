"""Derive the undivided seven-site test and its two original integer Bezout identities."""
from pathlib import Path
from math import factorial,gcd,lcm
import re,ast,hashlib,json,lzma,sys
from flint import fmpq_mpoly_ctx as CTX,fmpq_poly as P,fmpz_poly as Z
r=Path(__file__).resolve().parent
s=r.parents[1]/'lean/RKCert/ReviewedNative'
table=json.loads((r.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils/original.json').read_text())
K=CTX.get(('g','y'));g,y=K.gens();one=K.constant(1)
def mul(a,b):
    v=[K.constant(0)for _ in range(len(a)+len(b)-1)]
    for i,t in enumerate(a):
        for j,u in enumerate(b):v[i+j]+=t*u
    return v
def hop(a):
    v=[K.constant(0)]*(len(a)+1)
    for i,t in enumerate(a):v[i]-=g*t;v[i+1]+=t/(i+1)
    return v
def head(t):
    return [2*g**2*t*t*(t-1),-2*g*t*(2*t-1)*(t-2),(t-1)**2*(t-2)]
def ip(a,b):
    return sum(t*u*factorial(i)*factorial(j)/factorial(i+j+1)for i,t in enumerate(a)for j,u in enumerate(b))
def columns(u):
    p=head(one*u);q=head(y);h=hop(p);hh=hop(h)
    d=40320*ip(hh,q);t=40320*ip(hop([K.constant(0)]+h),q)
    m=40320*ip(hop(hh),q)
    assert m==-4*sum(v*g**i*u**j*y**k for (i,j,k),v in table['forms'][0][0])
    a=(3-u)*g;s2=2*t-a*d
    sites=[(j*u+1)*g for j in range(4)]+[1-g-2*g*y]
    hull=[one]
    for z in sites:hull=mul(hull,[-z,one])
    base=[sum(840*v/(i+k+1)for i,v in enumerate(hull))for k in range(3)]
    beta=1+2*y-y**2
    raw=beta*(d*d*base[2]-d*(t+s2)*base[1]+t*s2*base[0])
    return m,raw,d,t,base
def zp(q):
    t=q.to_dict()
    return [Z([int(t.get((i,j),0))for i in range(1+max(i for i,jj in t if jj==j))])if any(jj==j for i,jj in t)else Z() for j in range(1+max(j for i,j in t))]
def rec(p):return list(map(int,p))
def rr(v):return list(map(rec,v))
def bareiss(rows):
    a=[list(t)for t in rows];z=Z([1]);s=1
    for k in range(len(a)-1):
        j=next((j for j in range(k,len(a))if a[j][k]),None)
        if j is None:return Z()
        if j!=k:a[k],a[j]=a[j],a[k];s=-s
        t=a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                u=a[i][j]*t-a[i][k]*a[k][j];a[i][j],rem=divmod(u,z);assert not rem
        z=t
    return s*a[-1][-1]
def factor(src,key):return Z(ast.literal_eval(re.search(r'^def '+key+r' : ZP := (\[.*?\])$',src,re.M)[1]))
def bits(v):return max(abs(int(x)).bit_length()for p in v for x in p)
def run(u):
    m,full,draw,traw,araw=columns(u)
    # Coefficients really are integers (no rounding from split).
    def read(t):
        assert all(c.denominator==1 for c in t.to_dict().values())
        return zp(t)
    m,raw,d,t=map(read,(m,full,draw,traw))
    c=0
    for p in raw:c=gcd(c,int(p.content()))
    c=abs(c);raw=[a//c for a in raw]
    assert len(m)==4 and len(raw)==10 and c>0
    n,e=len(m)-1,len(raw)-1
    z=Z();blocks=[(m,j)for j in range(e)]+[(raw,j)for j in range(n)]
    N=n+e;bank=[[(p[i-j]if 0<=i-j<len(p)else z)for p,j in blocks]for i in range(N)]
    cof=[(-1)**j*bareiss([row[:j]+row[j+1:]for row in bank[1:]])for j in range(N)]
    whole=sum((p*w for p,w in zip(bank[0],cof)),Z());assert whole==bareiss(bank)
    assert whole.degree()==(89 if u==1 else 104)
    g0=z
    for w in cof:g0=g0.gcd(w)
    U=[w//g0 for w in cof]
    assert all(w*g0==v for w,v in zip(U,cof))
    R=[sum((v*w for v,w in zip(U,row)),Z())for row in bank]
    assert R[0] and not any(R[1:])
    tar=R[0]
    src=(s/f'SDIRK8ShortPencilData{u}.lean').read_text()
    f3,f12=[factor(src,f'pencil{n}{u}')for n in ('Three','Twelve')]
    f=f3*f12
    G,pa,pb=P(tar).xgcd(P(f));assert G==1
    c0=lcm(int(pa.denom()),int(pb.denom()));pa=Z((pa*c0).numer());pb=Z((pb*c0).numer())
    assert pa*tar+pb*f==c0 and c0>0
    print('shift',u,'raw D,S,seven-site bidegrees',draw.degrees(),traw.degrees(),full.degrees(),'; primitive content',c)
    print('Full padded determinant degree',whole.degree(),'; 12 original cofactor rows; cofactor-gcd degree',g0.degree(),'; reduced original target degree',tar.degree())
    print('Original integer target and degree-3 x degree-12 factor product give a positive Bezout scalar of',c0.bit_length(),'bits.')
    return dict(x=u,d=rr(d),s=rr(t),p=[rr(read(q))for q in araw],m=rr(m),z=rr(raw),content=c,
        U=rr(U[:e]),V=rr(U[e:]),target=rec(tar),f3=rec(f3),f12=rec(f12),bez=[rec(pa),rec(pb),c0])
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
cases=[run(u)for u in (1,2)];raw=(json.dumps(cases,separators=(',',':'))+'\n').encode()
p=r/'witness.json.xz'
if sys.argv[1:]==['--emit']:p.write_bytes(lzma.compress(raw))
else:assert not sys.argv[1:]
assert lzma.decompress(p.read_bytes())==raw
print('No discarded branch at beta=0, zero mass, colliding labels, a pivot loss, or a drop in resultant degree. Original witness SHA256:',hashlib.sha256(raw).hexdigest())
