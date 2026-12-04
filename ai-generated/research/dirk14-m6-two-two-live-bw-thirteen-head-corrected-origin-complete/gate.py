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
assert tuple(zg.DCO)==co.DCO and zg.H3==co.H3
make,pv,add,mul,sc,poly,linterp=co.make,co.pv,co.add,co.mul,co.sc,co.poly,co.linterp
co.prove_factors(co.H3,[[(-x)%p,1] for x in co.Xroots],p)

def moment(K,z,b,zero):
    one=K(1); x=z[1];F=list(map(K,co.DCO))
    assert all(s!=0 for s in z) and all(s!=t for i,s in enumerate(z) for t in z[i+1:])
    A=[]
    for i,s in enumerate(z):
        A.append(K(0) if i==1 and zero else pv(F,s/x,K)/b[i])
    if co.mode=="direct":
        fit=linterp(K,z[:3],A[:3])
        assert pv(fit,z[3],K)!=A[3]
        return
    c=K(0)
    for i,s in enumerate(z):
        prod=one
        for j,r in enumerate(z):
            if i!=j:prod*=s-r
        c+=A[i]/prod
    assert c!=0

F25=[[113,1],[54,21,20,85,108,107,92,53,78,86,128,118,28,90,66,112,51,40,8,4,125,52,75,37,1]]
co.prove_factors(nz.f25(),F25,p)
co.prove_factors(zg.RCO,zg.RAW13,p)
for f in F25:
    K=make(p,f);x=K.gen();z,b=nz.profile(x)
    moment(K,z,b,False)
for f in zg.RAW13:
    K=make(p,f);x=K.gen();x,y,u,bs=zg.nodes13(K,x)
    moment(K,[K(1),x,y,u],[bs[0],K(1),bs[1],bs[2]],True)
print("Prime 131: 25 delayed nonzero-coupling and 12 delayed zero-coupling places fail the fixed-origin quadratic fit.")

fac={101:[[3,1],[6,13,1]],24:[[29,68,96,1]],10:[[31,1],[35,1],[89,1]]}
lead={101:74,24:53,10:17}
ans={(101,3):(64,),(101,6):(105,45),(24,29):(58,52,68),
     (10,31):(11,),(10,35):(77,),(10,89):(64,)}
for x0,fs in fac.items():
    K=make(p,[0,1]); x=K(x0);o,n=K(0),K(1)
    y,V,k,W,N=co.profile(K,x)
    D=list(map(K,co.DCO));F=[d/x**i for i,d in enumerate(D)]
    H=linterp(K,[n,x,y],[pv(D,n/x,K),o,pv(D,y/x,K)/V])
    LX=sc(poly(K,n,y),1/((x-1)*(x-y)))
    assert pv(W,n,K)==1 and y*y*pv(W,y,K)==V
    assert pv(W,x,K)==0 and x*x*pv(N,x,K)==k
    E=add(add(F,[o,o]+sc(mul(W,H),-1)),[o,o]+sc(mul(N,LX),-1/k))
    assert len(E)==7 and all(pv(E,r,K)==0 for r in (n,x,y))
    e,res=co.divfield(E,poly(K,n,x,y),K)
    assert not res and len(e)==4 and e[-1]==lead[x0]
    co.prove_factors([int(w) for w in e],fs,p)
    for f in fs:
        K=make(p,f); x,u=K(x0),K.gen()
        v,delta=co.early_delta(K,x,u,False)
        es=ans[x0,f[0]]
        want=sum((K(c)*u**i for i,c in enumerate(es)),K(0))
        assert delta!=0 and delta==want
print("Prime 131: the early degree-six polynomial keeps full degree, and all nine quotient-cubic places fail the other-root fifth determinant.")
