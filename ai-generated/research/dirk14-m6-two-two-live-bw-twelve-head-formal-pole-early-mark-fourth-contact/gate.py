#!/usr/bin/env python3
"""Exact early mark primitive and later unchanged-a determinant guards."""
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
import contextlib,io,os,runpy,sys
from direct_rf import R
assert sys.argv[1:] in (["fast"],["direct"])
mode=sys.argv[1];direct=mode=="direct"
here=Path(__file__).resolve().parent
name="dirk14-m6-two-two-live-bw-twelve-head-formal-pole-first-three-mark-loci"
pins=dict(l.split("\t") for l in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=os.environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(os.pathsep)
folder=next(Path(r)/name for r in roots if (Path(r)/name/"SHA256SUMS").is_file()
    and sha256((Path(r)/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
orig=sys.argv[:];sys.path.insert(0,str(folder));sys.argv=[str(folder/"gate.py"),mode]
try:
    with contextlib.redirect_stdout(io.StringIO()):
        P=runpy.run_path(str(folder/"gate.py"))
finally:
    sys.argv=orig;sys.path.pop(0)
D=P["D"]
if direct:x=R([0,1])
else:
    import sympy as S
    import flint as Flt
    x=S.symbols('x')
q=x*x-4*x+1;y=-x*(x+1)/q;gold=x*x-3*x+1;dstar=5*x*x-14*x+5
H=5*x**3-6*x*x+4*x-1; C=x**3-4*x*x+6*x-5
G=3*x*x-7*x+3
Q1=77*x**6-171*x**5+178*x**4-115*x**3+53*x*x-16*x+2
Q2=2*x**6-16*x**5+53*x**4-115*x**3+178*x*x-171*x+77
Q3=(7*x*x-22*x+7)*(11*x**4-62*x**3+106*x*x-62*x+11)
def Pj(z,k):
    return z**(5+k)/(5+k)-(1+x+y)*z**(4+k)/(4+k)+(x+y+x*y)*z**(3+k)/(3+k)-x*y*z**(2+k)/(2+k)
J=[tuple(Pj(z,k) for k in range(3)) for z in (x**0,x,y)]
j0=(H/(20*q),-x**4*C/(20*q),x**4*(x+1)**3*gold*dstar/(20*q**5))
ss=(Q1/(25200*q*q),x**10*Q2/(25200*q*q),
    x**10*(x+1)**8*gold*Q3/(25200*q**12))
phi0=-x*(1+x)/(5*(1-2*x)*(2-x))
raw=[a-b for (a,_,_),b in zip(J,j0)]
raw+=[a*c-b*b-d for (a,b,c),d in zip(J,ss)]
raw+=[phi0-y+x*(x+1)*2*G/(5*(1-2*x)*(2-x)*q)]
# The last primitive calibration is (phi(0)-y) = x(x+1)*[5(1-2x)(2-x)-q]/
# [5(1-2x)(2-x)q], where the bracket is 3*(3x^2-7x+3).
raw[-1]=phi0-y-3*x*(x+1)*G/(5*(1-2*x)*(2-x)*q)
if direct:
    assert all(t==R(0) for t in raw)
    def coeff(z):
        assert z.q==(1,)
        return list(map(int,z.p))
else:
    assert all(S.cancel(t)==0 for t in raw)
    def coeff(z):return list(map(int,S.Poly(z,x).all_coeffs()[::-1]))
print("Exact early-mark primitive, zero-window and both-primitive determinant factorizations verified.")
def euclid(a,b,p):
    def norm(t):
        t=[int(v)%p for v in t]
        while t and not t[-1]:t.pop()
        return t
    a,b=norm(a),norm(b)
    while b:
        inv=pow(b[-1],-1,p)
        while len(a)>=len(b):
            k=len(a)-len(b);c=a[-1]*inv%p
            for j,u in enumerate(b):a[k+j]=(a[k+j]-c*u)%p
            while a and not a[-1]:a.pop()
        a,b=b,a
    return len(a)-1
for p in (1237,1361):
    if direct:
        roots=[a for a in range(p) if sum(int(d)*pow(a,i,p) for i,d in enumerate(D))%p==0]
        def gcd(a,b): return euclid(a,b,p)
    else:
        ctx=Flt.fmpz_mod_poly_ctx(p); ff=ctx(list(map(int,D))).factor()[1]
        assert all(f.degree()==1 and m==1 for f,m in ff)
        roots=sorted(int(-f[0]*pow(int(f[1]),-1,p))%p for f,m in ff)
        def gcd(a,b):return ctx(a).gcd(ctx(b)).degree()
    assert len(roots)==6 and len(set(roots))==6 and 429%p
    for a in roots:
        for m,B in enumerate(P["B"]):
            v=[0]*max(map(len,B))
            for i,c in enumerate(B):
                f=sum(int(D[k])*pow(a,k-1,p) for k in range(i+1,7))%p
                for j,z in enumerate(c):v[j]=(v[j]+f*int(z))%p
            assert len(v)-1==[10,10,12][m] and v[-1]!=0
            gs=[G,(H,C,gold*dstar)[m],(Q1,Q2,Q3)[m]]
            assert [gcd(v,coeff(g)) for g in gs]==[0,0,0]
    print(f"p={p}: all eighteen marker-specific split reductions preserve degree and the three protected gcds are one.")
