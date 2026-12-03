"""Exact finite-field incompatibility of all 24 physically assigned quartic clocks."""
import os,sys,itertools
from pathlib import Path
from hashlib import sha256
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",here.parent))
def pin(d,data):
    q=here.parent/d
    if not q.is_dir():q=repo/d
    b=(q/"MANIFEST.sha256").read_bytes();assert sha256(b).hexdigest()==data
    for l in b.decode().splitlines():
        h,n=l.split();assert sha256((q/n).read_bytes()).hexdigest()==h
    return q
pin("erk12-f11-three-bad-retained-live-closure","86b838ef9c862b24be4965769b9a98e070b6427f87d110a634a1f9adf7b58dac")
base=repo/"erk12-f11-real-dense-six-three-contacts"
assert sha256((base/"model.py").read_bytes()).hexdigest()=="deaaa444a303d313f5f0e9a6c0a309e04cedf116f11ca0b89312dd6e38a12e16"

sys.path.insert(0,str(base))
import model as m
import sympy as S
from flint import nmod_poly
th=m.T
def pol(z):return S.Poly(z.as_expr(),th)
def fixed(z):
    rr=[z.get((j,),m.F.zero) for j in range(6)]
    den=S.Poly(1,th)
    for r in rr:den=S.lcm(den,pol(r.denom))
    ff=[S.Poly(den.exquo(pol(r.denom))*pol(r.numer),th) for r in rr]
    return ff
U,V=fixed(m.HA),fixed(m.HB)
sn,sd=pol(m.sigma.numer),pol(m.sigma.denom)
J4=S.Poly(S.jacobi(4,1,1,2*th-1),th).monic()
J5=S.Poly(S.jacobi(5,1,1,2*th-1),th).monic()
assert J4.gcd(J5).degree()==0
def inte(e):return sum(z/(v[0]+1) for v,z in S.Poly(e,th).terms())
assert all(inte(th*(1-th)*J4.as_expr()*th**k)==0 for k in range(4))
assert sn.degree()==6 and sd.degree()==7
print("Jacobi quartic derived over Q; coprime to the quintic. Physical normalized opening sigma degrees 6/7.")

def run(p,roots):
    def read(q):
        zs=q.all_coeffs()
        return nmod_poly([int(t.p)*pow(int(t.q),-1,p) %p for t in reversed(zs)],p)
    u,v=map(lambda rr:list(map(read,rr)),(U,V));n,d=read(sn),read(sd)
    def ev(a,x):return sum((p1*pow(x,j,p) for j,p1 in enumerate(a)),nmod_poly([],p))
    def ig(a,x):return sum((p1*(pow(x,j+1,p)*pow(j+1,-1,p)%p) for j,p1 in enumerate(a)),nmod_poly([],p))
    assert len(set(roots))==4 and all(0<r<p for r in roots)
    assert all(int(S.Poly(J4.clear_denoms()[1],th).eval(r))%p==0 for r in roots)
    out=[]
    for rho,sig,x,y in itertools.permutations(roots):
        sig,x,y=[z*pow(rho,-1,p)%p for z in (sig,x,y)]
        a=n-d*sig;b=ig(u,y)*ev(v,x)-ig(v,y)*ev(u,x)
        gcd=a.gcd(b)
        assert a.degree()==7 and gcd.degree()==0
        out.append((a.degree(),gcd.degree()))
    assert len(out)==24
    print("prime",p,"split roots",roots,"all 24 literal assignments: degree seven preserved, gcd one")
for p,rr in [(59,[14,23,37,46]),(227,[24,51,177,204])]:run(p,rr)
