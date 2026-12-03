"""Original pre-y primitive target inversion; every original F8/F9 ordering."""
from itertools import permutations
from flint import arb,arb_mat,ctx
from hashlib import sha256
from os import environ
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
name = "erk12-f15-two-rough-six-equation-mesh"
home = here.parent / name
if not home.is_dir():
    home = Path(environ["RK_RESEARCH_DIR"]) / name
m = home / "MANIFEST.sha256"
assert sha256(m.read_bytes()).hexdigest() == (
    "ab7e1b9dfe9abf2735a039234c5503030cebd263fe96abf234c907cea7a20afd"
)
for line in m.read_text().splitlines():
    digest, name = line.split()
    assert sha256((home / name).read_bytes()).hexdigest() == digest
sys.path.insert(0, str(home))
from bound import read,ar
from scalar import add,mul,val,scale,I,nodal,solve
import sympy as S
ctx.prec=1500
X,t,s=S.symbols("X theta sigma")
O=arb(1)

def target(R):
    a,z,w=R["a"],R["z"],R["w"]
    def cv(p):
        p=S.Poly(p,X)
        return [ar(str(p.nth(i)))for i in range(p.degree()+1)]
    J=[S.Poly(S.jacobi(n,1,1,2*X-1),X).monic().as_expr()for n in range(7)]
    H=[S.integrate(X*(1-X)*p*p,(X,0,1))for p in J]
    aa=list(map(cv,J))
    ker=[arb(0)]
    for j in range(4):
        ker=add(ker,scale(aa[j],val(aa[j],a)/ar(str(H[j]))))
    beta=R["Q"][4]+ar("5/2")
    omega=beta*ar(str(H[4]))*(z-a)*(w-a)/val(R["Q"],a)
    u=-(val(aa[6],z)+omega*val(ker,z))/val(aa[4],z)
    C=add(add(aa[6],scale(aa[4],u)),scale(ker,omega))
    assert 0 in val(C,z) and 0 in val(C,w)
    assert 0 not in omega and 0 not in val(aa[4],z)
    return [[arb(0)]+R["Q"],[arb(0)]+C],omega

def universal():
    D=15*(t-2)**2; N=12*t*t-45*t+40
    A=N/D; B=2/t; V=t*A; W=V**3*(3*V*V-15*V+20)/16
    G=(3*t*t-15*t+20)*N*(t*N-2*D)
    U=[]
    for j in range(3):
        f=S.cancel(16*t*t*D**5*(A**(1+j)*(A-1)*(A-s)-W*B**(1+j)*(B-1)*(B-s)))
        p,r=S.div(f,G,t)
        assert r==0 and S.Poly(p,s).degree()==1 and S.Poly(p,t).degree()==9-j
        U.append(p)
    return [S.Poly(p,t)for p in U],G

def resultant(f,g):
    n=len(f)-1;m=len(g)-1
    f=[u for u in reversed(f)];g=[u for u in reversed(g)]
    assert 0 not in f[0] and 0 not in g[0]
    A=[[0]*k+f+[0]*(m-1-k)for k in range(m)]
    A+=[[0]*k+g+[0]*(n-1-k)for k in range(n)]
    return arb_mat(A).det()

def ingress(emit=False):
    _,R=read()
    LL,omega=target(R)
    U,G=universal()
    assert len(U)==3
    out=[]
    for order in permutations(range(4)):
        [rho,u,x,y]=[R["roots"][i]for i in order]
        sig=u/rho
        T=[O,sig,x/rho];K=nodal([0,O,sig])
        p=[[I([0]*j+K,v,O)for j in range(3)]for v in T]
        c=[solve(p,[val(P,t0)/rho for t0 in (rho,u,x)])[0]for P in LL]
        Ub=[[val([ar(str(S.Poly(P.nth(j),s).nth(i)))for i in range(2)],sig) for j in range(10)]
            for P in U]
        polys=[[sum(basis[j]*cc for basis,cc in zip(Ub,c0,strict=True))for j in range(10)]for c0 in c]
        d=resultant(*polys)
        assert 0 not in d,order
        out.append(abs(d).lower())
        if emit:print("rough order", ''.join(str(i+1)for i in order),"original saturated first3 resultant",d.str(12))
    r=min(out)
    assert r>ar(".0515")
    return r
if __name__=="__main__":
    print("smallest rigorous physical first3 resultant absolute lower bound",ingress(True).str(11))
