from ast import literal_eval
from contextlib import redirect_stdout
from hashlib import sha256
from itertools import permutations
from math import gcd,lcm
from pathlib import Path
import resource
import signal
import sys

PINS = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree",
    "9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot",
    "7314978959227025ff22e6d06dcd8f02eb6ba2d158110438429e25fc7197c3fd"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector",
    "1a447bd7e7644956b27fa56fe25ff258de44aeb69656aee23fe5d0a6af7b4ff5"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-primitive-inverse-plane",
    "2e05a72bd24b8b23ed513736ebf231d784671775064f3d769279bf03e74e4f61"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-all-shape-projective-reverse-norm",
    "154030017f0c8ecfe1b373b98bb5a68fd07460a4f9ae6187869b1907fad71ced"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-leftover-zero-quartic-initial-selector",
    "ce9c9db5bd87118ced1858c5357f4af06cd24b77201f5d3ebfcdd921e6491ef9"
  ]
]
FILES = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/replay.py",
    "8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/receipt.txt",
    "21e2aa96e4cf47f74bb6f8f0d6d1d4b9aa3296ab51f4a08925e2f8dc24825998"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector/replay.py",
    "45fe0fd55da9d4140939ee903c694625dba6b54e43903739ceeb8faa217514ad"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector/receipt.txt",
    "fd2360dafd4b94745e8cc687891062bc597632f9f87b117edf134a2321f79ec2"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-leftover-zero-quartic-initial-selector/receipt.txt",
    "e72c22b1e6a93c2110d3de1a895516c33a30cdccedff11c9cbd17091c66905e7"
  ]
]
EXACT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree"
PILOT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/receipt.txt"
OLD = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector"
QUARTIC = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-leftover-zero-quartic-initial-selector/receipt.txt"
P = 47
H = (9,7,22,20,44,26,12,14,41,43,40,30,1,1)
R0 = (34,30,13,11,24,39,40,27,4,34,31,34,40)
CAP = (260,112)
OUT = sys.stdout

def stop(why):
    print('OPEN fixed degree-13 plane/reverse:',why,file=OUT,flush=True)
    raise SystemExit(2)

def deadline(_s,_f):
    stop('time cap')

def hard(kind,maxvalue):
    _,old=resource.getrlimit(kind)
    v=maxvalue if old==resource.RLIM_INFINITY else min(old,maxvalue)
    resource.setrlimit(kind,(v,v))

class Discard:
    size=0
    def write(self,s):
        self.size+=len(s.encode('utf-8'))
        if self.size>64*1024:
            stop('canonical prefix stdout cap')
        return len(s)
    def flush(self):
        pass

if not __debug__:
    raise SystemExit('assertions must be enabled')
assert len(sys.argv)<=2
hard(resource.RLIMIT_AS,3*1024**3)
hard(resource.RLIMIT_FSIZE,64*1024)
signal.signal(signal.SIGALRM,deadline)
signal.setitimer(signal.ITIMER_REAL,145)
base=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent

def checked(path,h):
    d=path.read_bytes()
    assert sha256(d).hexdigest()==h,path
    return d

for n,h in PINS:
    d=base/n
    for line in checked(d/'SHA256SUMS',h).decode().splitlines():
        hx,f=line.split('  ',1)
        checked(d/f,hx)
data={n:checked(base/n,h) for n,h in FILES}
obs=data[PILOT].decode().splitlines()
site='one pinned scale/r pair '+str(H)+' '+str(R0)+' canonical F=0, r^36 leader '
leaders=[literal_eval(x[len(site):]) for x in obs if x.startswith(site)]
assert len(leaders)==1 and type(leaders[0]) is tuple and any(leaders[0])
assert len(leaders[0])<=13 and all(type(c) is int and 0<=c<P for c in leaders[0])
assert 'canonical M row-major exact residue coordinates '+str(((),)*12) in obs
assert data[QUARTIC].decode().splitlines()[-1]=='EMPTY entire paid quartic r=0 residue chart'
old_lines=data[OLD+'/receipt.txt'].decode().splitlines()
header='common primitive Delta,U,V residues: '
lines=[x[len(header):] for x in old_lines if x.startswith(header)]
assert len(lines)==1
old_trip=literal_eval(lines[0])
assert len(old_trip)==3 and all(type(v) is tuple and len(v)<=13 for v in old_trip)
assert all(type(n) is int and 0<=n<P for v in old_trip for n in v) and any(old_trip[0])

from flint import fmpz_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
src=base/EXACT/'replay.py'
raw=data[EXACT+'/replay.py'].decode()
fence='\n# Homogenize the affine tenth recovery once at matrix level, then use'
assert raw.count(fence)==1
pre=raw.split(fence,1)[0]
assert pre.rstrip().endswith('rows=[[q.get((j,),K.zero)for q in cs]for j in (1,2,3,4)]')
env={'__file__':str(src)}
with redirect_stdout(Discard()):
    exec(compile(pre,str(src)+' [fixed five-read lineage only]','exec'),env)
assert 'ns' not in env and 'M' not in env
rows=env['rows']
assert len(rows)==4 and all(len(row)==3 for row in rows)
b1,b2,b3,b4=[row[0] for row in rows]
del env,rows
signal.setitimer(signal.ITIMER_REAL,45)

S=fmpz_mod_poly_ctx(P)
T=S.gen()
h,r=S(list(H)),S(list(R0))
assert h.degree()==13 and h.is_monic() and h.is_irreducible()
assert h.gcd(h.derivative()).is_one()
filled=S([-1,20,-120,300,-330,132]).compose(2*T)
guard=T*(T-30)*(T-37)*(T*T+7*T+38)*filled
assert h.gcd(guard).is_one()
K=fq_default_ctx(modulus=h,var='a',fq_type='FQ_NMOD')
R=fq_default_poly_ctx(K)
k0,k1=K(0),K(1)
assert K([0,1])==K.gen()
def klist(xs):
    return K(list(xs)) if xs else k0
def kcoeff(z):
    return tuple(int(x)%P for x in z.to_list())
def powers(a,n,one,mod=None):
    out=[one]
    for _ in range(n):
        nxt=out[-1]*a
        out.append(nxt if mod is None else nxt%mod)
    return out

old_src=base/OLD/'replay.py'
rs=data[OLD+'/replay.py'].decode()
lo='\ndef deg(z):'
hi='\ncoeffs = common_primitive(trip)'
assert rs.count(lo)==rs.count(hi)==1
piece=lo+rs.split(lo,1)[1].split(hi,1)[0]+hi+'\n'
piece=compile(piece,str(old_src)+' [unaltered common triple normalization only]','exec')
tp,rp=powers(T,2*CAP[0],S(1),h),powers(r,2*CAP[1],S(1),h)
def evaluate(poly):
    out=S(0)
    for (i,j),x in poly.items():
        assert 0<=i<=2*CAP[0] and 0<=j<=2*CAP[1]
        if x%P:
            out+=(x%P)*tp[i]*rp[j]
    return klist([int(c) for c in (out%h).coeffs()])

all_trips=[tuple(klist(a) for a in old_trip)]
assert all_trips[0][0]!=k0
for name,bi in (('B1',b1),('B2',b2)):
    parts=[v for z in (bi,b3,b4) for v in (z.a,z.b)]
    e={'parts':parts,'CAP':CAP,'stop':stop,'gcd':gcd,'lcm':lcm}
    exec(piece,e)
    a=tuple(evaluate(b) for b in e['coeffs'])
    assert len(a)==3
    print('exact triple',name,tuple(e['deg'](b) for b in e['trip']),
          'fixed residues',tuple(kcoeff(c) for c in a),file=OUT,flush=True)
    if a[0]==k0:
        assert a[1]==a[2]==k0,'violates original B3/B4 derivative implication'
        stop('new '+name+' pivot is not a unit')
    all_trips.append(a)
    del e
del b1,b2,b3,b4,parts,tp,rp
assert len(all_trips)==3
print('PAID three exact B3/B4 plane pivots at the fixed coordinate',file=OUT,flush=True)

signal.setitimer(signal.ITIMER_REAL,12)
left=[u/d for d,u,v in all_trips]+[k1,k0]
right=[v/d for d,u,v in all_trips]+[k0,k1]
assert left[3:]==[k1,k0] and right[3:]==[k0,k1]
dc0=[-1,20,-120,300,-330,132]
dc=S(dc0)
assert dc.degree()==5 and dc.gcd(dc.derivative()).is_one()
dcs=[K(c)/K(132) for c in dc0[:5]]

def matrix(v,zero,ds):
    a,*b=v
    col=[a+ds[1]*b[3],*b]
    cols=[col]
    for _ in range(4):
        col=[(col[i-1] if i else zero)-col[4]*ds[i] for i in range(5)]
        cols.append(col)
    return [[cols[j][i] for j in range(5)] for i in range(5)]

def det(a,zero,one):
    n=len(a)
    v=zero
    for js in permutations(range(n)):
        term=one
        for i,j in enumerate(js):
            term=term*a[i][j]
        inv=sum(j>k for i,j in enumerate(js) for k in js[i+1:])
        v=v-term if inv%2 else v+term
    return v

def inverse_reads(col,zero,one,ds):
    a=matrix(col,zero,ds)
    delta=det(a,zero,one)
    u=[]
    for j in range(5):
        b=det([[row[k] for k in range(5) if k!=j] for row in a[1:]],zero,one)
        u.append(-b if j%2 else b)
    for i,row in enumerate(a):
        val=sum((x*y for x,y in zip(row,u)),zero)
        assert val==(delta if i==0 else zero)
    return delta,u

def quo(a,b):
    q,rr=divmod(a,b)
    assert rr.is_zero() and q*b==a
    return q

def coeff(f,n):
    return f[n] if f.degree()>=n else k0

p0,p1=R([k0]),R([k1])
dr,ur=inverse_reads([R([v,u]) for u,v in zip(left,right)],p0,p1,[R([v]) for v in dcs])
di,ui=inverse_reads(left,k0,k1,dcs)
assert dr.degree()<=5 and all(u.degree()<=4 for u in ur)
assert di==coeff(dr,5) and ui==[coeff(u,4) for u in ur]
if dr.is_zero():
    fin=p1
else:
    g=ur[3].gcd(ur[4])
    assert not g.is_zero(),'identically unit-compatible inverse contradicts inverse-plane lemma'
    sr=quo(g,g.gcd(g.derivative()))
    fin=quo(sr,sr.gcd(dr))
    assert fin.is_monic() and fin.gcd(fin.derivative()).is_one()
    assert fin.gcd(dr).is_one()
iphi=di!=k0 and ui[3]==ui[4]==k0
assert 0<=fin.degree()+int(iphi)<=3
bothf=fin.gcd(ur[1]).gcd(ur[2])
bothi=iphi and ui[1]==ui[2]==k0
target=quo(fin,bothf)
itarget=iphi and not bothi
print('geometric unit directions finite/infinite',fin.degree(),int(iphi),
      'historically both poles',bothf.degree(),int(bothi),file=OUT,flush=True)

def signed_product():
    x=fmpz_poly([0,1])
    D=fmpz_poly(dc0)
    n=[x**5*c for c in dc0]
    n[5]-=6*D
    n[4]+=15*x*D
    n[3]-=10*x*x*D
    q=[fmpz_poly([0]) for _ in range(5)]
    q[4]=n[5]
    for j in range(3,-1,-1):
        q[j]=n[j+1]+x*q[j+1]
    assert q[4]==132*x**5-6*D and max(f.degree() for f in q)==6
    assert all(n[j]==((q[j-1] if j>0 else 0)-(x*q[j] if j<5 else 0)) for j in range(6))
    g={(i,j):int(c) for j,f in enumerate(q) for i,c in enumerate(f.coeffs()) if int(c)!=0}
    assert {j:coef for (i,j),coef in g.items() if i==6}=={3:1320}
    out={}
    for (i,j),c in g.items():
        for (k,l),d in g.items():
            ij=i+l,j+k
            out[ij]=out.get(ij,0)+c*d
    assert all(i<=10 and j<=10 and c==out.get((j,i),0) for (i,j),c in out.items())
    return [(i,j,c) for (i,j),c in sorted(out.items()) if i>=j and c!=0]

rr=signed_product()
def reverse_value(a,b,c,zero,one):
    aa,cc=powers(a,10,one),powers(c,10,one)
    sp=[2*one,-b]
    for i in range(2,11):
        sp.append(-b*sp[i-1]-a*c*sp[i-2])
    val=zero
    for i,j,x in rr:
        val=val+(x%P)*aa[10-i]*cc[j]*(one if i==j else sp[i-j])
    return val

assert reverse_value(k1,-k1,k0,k0,k1)==K(6)
assert reverse_value(k1,-2*k1,k1,k0,k1)==K(400%P)
assert reverse_value(k0,-k1,k1,k0,k1)==K((1320*126)%P)
assert reverse_value(k0,k0,k1,k0,k1)==k0
if target.degree()>0:
    u0,u1,u2=ur[:3]
    nr=reverse_value(u2,-u1-2*u2,u0+u1+u2,p0,p1)
    assert nr.degree()<=40
    kept=target.gcd(nr)
else:
    kept=p1
if itarget:
    u0,u1,u2=ui[:3]
    np=reverse_value(u2,-u1-2*u2,u0+u1+u2,k0,k1)
    ipass=np==k0
    print('projective infinity independent reverse norm',kcoeff(np),file=OUT,flush=True)
else:
    ipass=False
print('independent norm input and retained finite/infinite',target.degree(),int(itarget),
      kept.degree(),int(ipass),file=OUT,flush=True)
print('retained finite monic polynomial (ascending coefficients)',
      tuple(kcoeff(c) for c in kept.coeffs()),file=OUT,flush=True)
if kept.degree() or ipass:
    print('OPEN necessary unit-marker directions only, no lift',file=OUT,flush=True)
elif target.degree() or itarget:
    print('EMPTY non-both-poles unit-marker directions by independent norm at fixed coordinate',
          file=OUT,flush=True)
elif fin.degree() or iphi:
    print('NO NEW reverse-norm obstruction: only already-excluded both-poles directions',
          file=OUT,flush=True)
else:
    print('EMPTY by unit inverse-plane criterion before reverse norm at fixed coordinate',
          file=OUT,flush=True)
signal.setitimer(signal.ITIMER_REAL,0)
