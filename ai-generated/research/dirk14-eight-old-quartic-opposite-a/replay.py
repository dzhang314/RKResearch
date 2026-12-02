#!/usr/bin/env python3
"""Opposite actual double-null old radical, full rooted checks and all real scales."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from flint import arb,arb_poly,arb_mat,ctx
from sympy import Poly as SP, Rational as Q, expand, jacobi, sqrt, symbols

R=Path(__file__).resolve().parents[1]
P=R/"dirk14-eight-old-quartic-moving-boole"
M=P/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="340a066f216557d9fd864b6bcdeff07851341f84b965c8ce7fb566e5dd2690b2"
for l in M.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((P/f).read_bytes()).hexdigest()==h
spec=spec_from_file_location("literal_old_head",P/"replay.py")
old=module_from_spec(spec)
spec.loader.exec_module(old)
path=P/"replay.py"
start="\ndef build(r,which=-1):"
stop="\ndef orientation(r):"
source=start+path.read_text().split(start,1)[1].split(stop,1)[0]
changes=[
    ("a=q(1,2)-K.from_sympy(d)","a=q(1,2)+K.from_sympy(d)"),
    ("beta=5*K.from_sympy(d)/(3*j0.k)","beta=-5*K.from_sympy(d)/(3*j0.k)"),
    ('if which<0:assert bool(Q(".14")<zz<Q(".17"))',
     'if which<0:assert bool(Q(".895")<zz<Q(".897"))'),
    ('else:assert bool(Q(".76")<zz<Q(".80"))',
     'else:assert bool(Q(".827")<zz<Q(".829"))'),
]
for a,b in changes:
    assert source.count(a)==1
    source=source.replace(a,b)
ns=old.__dict__.copy()
exec(compile(source,str(path),"exec"),ns)
build=ns["build"]

ctx.dps=210
B=lambda x:arb(str(x))
I,Z=B(1),B(0)
X=arb_poly([Z,I])
nz=lambda v: (0 not in v)
def sign(x):return 1 if x>0 else -1 if x<0 else 0
def root(f,l,r):
    l,r=map(Q,(l,r))
    sl=sign(f(B(l)))
    assert sl*sign(f(B(r)))==-1
    while r-l>Q(1,10**95):
        u=(l+r)/2
        v=sign(f(B(u)))
        assert v
        if v==sl:l=u
        else:r=u
    x=B(l).union(B(r))
    assert nz(f.derivative()(x))
    return x

def all_scales():
    r=Q(249,1000)
    a0=Q(1,2)+sqrt(Q(1,8)-Q(3,2)*(Q(1,2)-r)**2)
    a=B("1/2")+B(Q(1,8)-Q(3,2)*(Q(1,2)-r)**2).sqrt()
    assert B("1/2")<a<1
    T=symbols("T")
    gp=SP(jacobi(6,1,1,2*T-1),T).monic()
    J6=SP(jacobi(6,0,2,2*T-1),T).monic()
    assert gp==SP(gp.as_expr().subs(T,1-T),T)
    assert J6==SP(-((1-T)*gp.as_expr()/7).diff(T),T)
    assert expand(7*T*T-7*T+2-T**4*(2*T*T-7*T+7)
        +(T-2)*(T-1)*(T+1)*(2*T-1)*(T*T-T+1))==0
    foot=a**4*(2*a*a-7*a+7)/(7*a*a-7*a+2)
    assert foot>1
    G=arb_poly([B(gp.nth(i))for i in range(7)])
    pol=arb_poly([G[k]*(a**k-foot)for k in range(7)])
    assert nz(pol[6])
    bounds=((".0289",".0291"),(".1558",".1562"),(".3592",".3595"),
            (".5985",".5989"),(".8150",".8154"),(".9392",".9395"))
    ss=[root(pol,l,r) for l,r in bounds]
    print("Six simple physical positive scales, exhausting the original Jacobi equation:",bounds)
    gram_sign=[]
    for s in ss:
        bx,ax=1-s,1-a*s
        assert 0<bx<ax<1
        assert nz(G(s)) and nz(G(a*s))
        w=X*arb_poly.from_roots([I,bx,ax])
        m=[(w*X**j).integral()(I)for j in range(10)]
        K=arb_mat([[m[i+j]for j in range(4)]for i in range(4)])
        det=K.det()
        assert nz(det)
        coeff=list(K.solve(arb_mat([[-v]for v in m[4:8]])))
        C=-m[8]-sum((x*y for x,y in zip(m[4:8],coeff)),Z)
        assert nz(C)
        gram_sign.append((sign(det),sign(C)))
    print("Live signed quartic Gram and amplitude pivots for all six scales:",gram_sign)
    return a0,a,ss

if __name__=="__main__":
    e=build(Q(249,1000),-1)
    f=build(Q(249,1000),1)
    print("Opposite actual two-root old bank: both embeddings satisfy all 200 exact rooted reads and identical required ranks.")
    aa,a,ss=all_scales()
    assert e.a==e.K.from_sympy(aa) and f.a==f.K.from_sympy(aa)
    print("All six scales use the actual opposite double-null clock, not a dirty-site or scalar-only reparameterization.")
