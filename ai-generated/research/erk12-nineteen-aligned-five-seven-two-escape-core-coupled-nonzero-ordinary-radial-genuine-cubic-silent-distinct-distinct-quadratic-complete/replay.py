from pathlib import Path
from hashlib import sha256
from functools import reduce
from contextlib import redirect_stdout
from io import StringIO

base=Path(__file__).resolve().parent.parent
p=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-quadratic-regular-exit'/'replay.py'
assert sha256((p.parent/'SHA256SUMS').read_bytes()).hexdigest()=='484d2ed645d48d5fb16e0f39826e8d64e3bb73ad2704d45e1e3ffc59daaf36f8'
assert sha256(p.read_bytes()).hexdigest()=='550fc471f04d0b365d5f3d50aa6f368229c2cff4648f3939e33df641841aa553'
source,tail=p.read_text().split('\nfrom pathlib import Path',1)
assert 'test(' in tail
Dct={}
with redirect_stdout(StringIO()):exec(compile(source,str(p),'exec'),Dct)
globals().update({k:v for k,v in Dct.items()if not k.startswith('__')})
def gg(*q):
 return reduce(lambda u,v:u.gcd(v),[z.n for z in q])

assert gg(d,d0-a*gamma/8).degree()==0
assert gg(D(RF(1)),T(RF(1)),zeta-gamma/4).degree()==0
assert gg(norm(D,Q),norm(Q,T),norm(zeta*(x-2)+gamma/4,Q)).degree()==0
print('true distinct/distinct harmonic quadratic: no zero old D slope or occupied canceled late pole')
assert gg(Dg(RF(1)),Cp(RF(1))).degree()==0
assert gg(norm(Dg,Q),norm(Cp,Q)).degree()==0
rrank=gg(norm(Dg,T),norm(Cp,T))
assert rrank.degree()==14 and norm(D,T).n%rrank==0
print('every old tenth singleton has a nonvanishing actual head coefficient')

parrank=gg(det,RR[0]*V[1]-RR[1]*V[0],RR[1]*U[0]-RR[0]*U[1])
assert parrank.degree()==27
assert (T(RF(1)).n*norm(Q,T).n)%parrank==0
print('a consistent silent parameter rank loss would require an excluded earlier clock collision')

fac=B10[2].n.factor()[1]
assert [(q.degree(),m)for q,m in fac]==[(4,1),(13,1)]
p4,p13=fac[0][0],fac[1][0]
assert pi.n%p4==0
def bv(q):
 g,h,_=(q.d%p13).xgcd(p13)
 assert g.degree()==0
 return ((q.n%p13)*(h/g[0]))%p13
def inverse(a):
 g,h,_=a.xgcd(p13);assert g.degree()==0
 return (h/g[0])%p13
assert bv(B10[2])==0
s=(-bv(B10[0])*inverse(bv(B10[1])))%p13
for II,HH in (Dg,Hg),(Cp,Hp):
 Uu=quo(HH**2-HH*II*rr-qq*II*(P*II-m*HH),(x-1)*Q*T)
 h=PF(0)
 for q in reversed(Uu.a):h=(h*s+bv(q))%p13
 assert h.degree()==12 and h.gcd(p13).degree()==0
print('degree-13 linear tenth fails both true squares; the other leader factor forces pi=0')
assert ff.degree()==126 and ff.gcd(G).degree()==0
print('the old F126 exclusion now exhausts the silent distinct/distinct true harmonic quadratic')
