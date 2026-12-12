from pathlib import Path
from hashlib import sha256
from json import loads
from flint import fmpq_poly,fmpz_mod_poly_ctx
from math import comb
from contextlib import redirect_stdout
from io import StringIO
base=Path(__file__).resolve().parent.parent
pp=base/"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs"/'replay.py'
pins=loads("[[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs\",\"c0efb8d720a604cf49a1dcf1b96b81615e2ba47f6b2b40b3b1cc639b7b2ffeee\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree\",\"9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b\"]]")
for d,h in pins:
    assert sha256((base/d/'SHA256SUMS').read_bytes()).hexdigest()==h,d
assert sha256(pp.read_bytes()).hexdigest()=='654680037eb3120a41adbde2ffda6779bee07c6c0e7107d9d69d5d977022f3d1'
G={'__file__':str(pp)}
with redirect_stdout(StringIO()):
 exec(compile(pp.read_text().split('\nfrom flint import fmpz_poly,fmpq_poly',1)[0],str(pp),'exec'),G)
F,M=G['F'],G['Ms']
S=G['z']
t=fmpq_poly([0,1])
assert 528%47!=0
q=528*t**4-528*t**3+180*t*t-24*t+1
q=q/q.leading_coefficient()
def R(a):
    return (a if type(a)==fmpq_poly else fmpq_poly([a]))%q

from collections import defaultdict
p=47;P=fmpz_mod_poly_ctx(p);X=P.gen()
assert q(33).numerator%47==0 and q(38).numerator%47==0
assert q(33).denominator%47!=0 and q(38).denominator%47!=0
def mod(a,n):
    b=a(n);return int(b.numerator)*pow(int(b.denominator)%47,-1,47)%47
def initial(f):
    # One exact expansion in s=r-2 and one order computation over Q in q(t).
    deg=max(j for i,j in f)
    cols=[defaultdict(int)for j in range(deg+1)]
    for (i,j),c in f.items():
        for k in range(j+1):cols[k][i]+=c*comb(j,k)*2**(j-k)
    inv=defaultdict(int)
    for j,row in enumerate(cols):
        for i,c in row.items():
            if c:
                for k in range(j+1):inv[i,k]+=c*comb(j,k)*(-2)**(j-k)
    assert {key:c for key,c in inv.items()if c}==f
    least=None;res={}
    for j,C0 in enumerate(cols):
        if not any(C0.values()):continue
        h=fmpq_poly([C0[i]for i in range(max(C0)+1)])
        orig=h
        e=0
        while 1:
            qq,rr=divmod(h,q)
            if rr:break
            h=qq;e+=1
        assert h*q**e==orig and rr==h%q
        total=e+j
        if least is None or total<least:least=total;res={}
        if total==least:res[(e,j)]=rr
    assert least is not None
    return least,res
nf,fc=initial(F)
ma=[initial(g)for g in M]
nm=min(q[0]for q in ma)
mc=[b if a==nm else {}for a,b in ma]
assert nf==nm==28 and all(d==28 for d,co in ma)
assert set(fc)=={(i,28-i)for i in range(29)}
assert all(set(b)=={(i,28-i)for i in range(2,29)}for b in mc)
print('exact common first ideal order: F and all 12 entries of M = 28')
rank,mins,resh=G['rank'],G['mins'],G['reshape']
for a in (33,38):
    def poly(b,deg):
        val=[0]*(deg+1)
        for (i,j),co in b.items():val[i]=mod(co,a)
        return P(val)
    FF=poly(fc,nf);MM=[poly(bb,nm)for bb in mc]
    gm=P(0)
    for u in mins(resh(MM),3):gm=gm.gcd(u)
    g=gm.gcd(FF)
    ff_at_inf=int(FF[nf]) if FF.degree()==nf else 0
    mm_at_inf=rank(resh([int(h[nm]) if h.degree()==nm else 0 for h in MM]),47)

    c,t={33:(11,22),38:(44,33)}[a]
    assert FF.degree()==28 and int(FF(0))==c
    assert gm==X**6 and g==1
    assert ff_at_inf==t and mm_at_inf==3
    print('residue, finite minor gcd, F(0), combined gcd, pole F, pole M rank',
          a,gm,c,g,t,mm_at_inf,flush=True)
print('both integral rational leftover-r=2 residues excluded in the paid chart')
