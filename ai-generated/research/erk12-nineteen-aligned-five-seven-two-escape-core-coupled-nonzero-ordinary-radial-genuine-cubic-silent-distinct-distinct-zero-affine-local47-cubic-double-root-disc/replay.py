from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO

base=Path(__file__).resolve().parent.parent
src=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-cubic-centre-disc'/'replay.py'
assert sha256((src.parent/'SHA256SUMS').read_bytes()).hexdigest()=='898a5ef5533dd1d00d97c5d4bf0d1e69542c7cdfbabf5bbf91f63868c6c84754'
assert sha256(src.read_bytes()).hexdigest()=='995c296a5943f9fe5c6cabb8fe4739ea4023a90eef7cbb26661762736330289e'
z={'__file__':str(src)}
with redirect_stdout(StringIO()):
 exec(compile(src.read_text(),str(src),'exec'),z)
FF,A,F,Ms,p,P,hp,lcm,mins,reshape=(z[k]for k in
                         ('FF','A','F','Ms','p','P','hp','lcm','mins','reshape'))

t0,r0=37,11
x=P.gen();q=(x-r0)**2
G=P([z['red'](e) for e in A])
assert G.degree()==13 and G.is_monic()
parts=[(h,m)for h,m in G.factor()[1]if h(r0)==0]
assert parts==[(x-r0,2)]
def evalt(d,dt=0):
 c=[0]*(max(j for i,j in d)+1)
 for (i,j),v in d.items():
    if i>=dt:c[j]=(c[j]+v*(i if dt else 1)*pow(t0,i-dt,p))%p
 return P(c)
def ed(u):
 a,b=divmod(u,q)
 assert b==0
 return int(a(r0))
ff=evalt(F);ff_t=int(evalt(F,1)(r0))
ff_q=ed(ff)
assert ff.degree()==36 and ff_t==31 and ff_q==27
m0=[evalt(d)for d in Ms]
mq=[ed(h)for h in m0]
wt=[int(evalt(d,1)(r0))for d in Ms]
B=reshape([(a*ff_t-ff_q*b)%p for a,b in zip(mq,wt)])
md=[v%p for v in mins(B,3)]
assert md==[23,4,37,28]
print('t residue 37: exact gcd reduces with (r-11) precisely twice')
print('monic division by (r-11)^2: F_t and reduced F quotient',ff_t,ff_q)
print('unit-scaled bracket and maximal minors',B,md)
