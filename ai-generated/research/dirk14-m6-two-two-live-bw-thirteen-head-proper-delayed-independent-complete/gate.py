"""Exact corrected-origin early and delayed scales in the full quadratic denominator band."""
import importlib.util
from os import environ,pathsep
from pathlib import Path
here=Path(__file__).resolve().parent
rr=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
pins=[row.split("\t")[0] for row in (here/"PINNED.tsv").read_text().splitlines()[1:]]
def load(tag,suffix,fn):
    n=next(p for p in pins if p.endswith(suffix))
    p=next(r/n/fn for r in rr if (r/n/fn).is_file())
    spec=importlib.util.spec_from_file_location(tag,p)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    return m

co=load("early_other","thirteen-head-early-independent-other-root","common.py")
zg=load("old_gzero","all-weighted-zero-g-early-gaps","data.py")
nz=load("old_nonzero","raw16-raw13-pure-scale-exclusion","common.py")
p=131
assert all(p%i for i in range(2,co.isqrt(p)+1))
make,pv,add,mul,sc,poly,linterp,I=co.make,co.pv,co.add,co.mul,co.sc,co.poly,co.linterp,co.inta
F25=[[113,1],[54,21,20,85,108,107,92,53,78,86,128,118,28,90,66,112,51,40,8,4,125,52,75,37,1]]
co.prove_factors(nz.f25(),F25,p)
co.prove_factors(zg.RCO,zg.RAW13,p)

def gcd(K,a,b):
    if co.mode=="fast":
        Q=co.fq_default_poly_ctx(K)
        return list(Q(a).gcd(Q(b)).coeffs())
    while b:a,b=b,co.divfield(a,b,K)[1]
    if a:return sc(a,1/a[-1])
    return a

def residuals(K,z,H,zero):
    o,n=K(0),K(1)
    _,x,y,u=z
    p5=poly(K,o,n,x,y,u); Xp5=[o]+p5
    J5=I(K,p5); K5=I(K,Xp5)
    ext=[0,2,3] if zero else [0,1,2]
    chi2=linterp(K,[z[i] for i in ext],[-pv(J5,z[i],K)/H[i] for i in ext])
    assert pv(chi2,x,K)==(o if zero else -pv(J5,x,K)/H[1])
    assert pv(chi2,u,K)==-pv(J5,u,K)/H[-1]
    chi3=linterp(K,z,[o if zero and s==x else -pv(K5,s,K)/w for s,w in zip(z,H,strict=True)])
    polys=[add(mul(chi2,K5),sc(mul(chi3,J5),-1))]
    rows=[[s*(s-x)*w for s,w in zip(z,H,strict=True)]]
    if not zero:rows.append([s*w for s,w in zip(z,H,strict=True)])
    for r in rows:
        B=linterp(K,[o]+list(z),[o]+r);IB=I(K,B)
        head=linterp(K,z,[o if zero and a==x else pv(IB,a,K)/w for a,w in zip(z,H,strict=True)])
        polys.append(add(mul(chi2,IB),mul(head,J5)))
    g=[]
    for s in polys:
        f,rem=co.divfield(s,Xp5,K)
        assert not rem and len(f)==4
        g=gcd(K,g,f)
    return g,J5,K5,chi3

for f in zg.RAW13:
    K=make(p,f); x=K.gen();x,y,u,b=zg.nodes13(K,x)
    z=[K(1),x,y,u]
    assert all(j!=0 for j in z) and len(co.trim(z))==4
    assert all(v!=w for i,v in enumerate(z) for w in z[i+1:]) and all(v!=0 for v in b)
    ans=residuals(K,z,[b[0],K(1),b[1],b[2]],True)
    assert len(ans[0])==1
print("Prime 131: all 12 P12 places have two coprime genuine fifth residual cubics, without any scale equation.")

def comparisons(K,z,b):
    assert all(a!=0 for a in z+b)
    assert all(a!=e for i,a in enumerate(z) for e in z[i+1:])
    rr=[[c*s**i/w for i,c in enumerate(co.DCO)] for s,w in zip(z,b,strict=True)]
    if co.mode=="fast":
        f=[linterp(K,z[:3],[rr[i][j] for i in range(3)]) for j in range(7)]
        a,b=[[rr[i][j]-pv(f[j],z[i],K) for j in range(7)] for i in (3,4)]
    else:
        ss=[z[:3]+[z[j]] for j in (3,4)]
        a,b=([sum(rr[i][j]/pv(poly(K,*(r for l,r in enumerate(s) if l!=k)),z[i],K)
                   for k,i in enumerate([0,1,2,m])) for j in range(7)]
             for m,s in zip((3,4),ss,strict=True))
    assert a[-1]!=0 and b[-1]!=0 and len(gcd(K,a,b))==1

for f in F25:
    K=make(p,f);x=K.gen()
    z,b=nz.profile(x)
    g,J5,K5,chi3=residuals(K,z,b,False)
    assert len(g)==2
    v=-g[0]/g[1]
    assert v!=0 and all(v!=w for w in z)
    bv=-pv(K5,v,K)/pv(chi3,v,K)
    assert bv!=0 and pv(J5,v,K)==0
    comparisons(K,list(z)+[v],list(b)+[bv])
print("Prime 131: all 25 F25 places give a genuine linear fifth fibre and two coprime full sextic scale comparisons.")
