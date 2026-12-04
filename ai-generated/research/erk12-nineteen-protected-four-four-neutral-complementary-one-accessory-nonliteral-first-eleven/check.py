"""Exact checks for the one-accessory first-score cut in the honest fixed field."""
import importlib.util
from pathlib import Path
source=Path(__file__).resolve().parent.parent/"erk12-nineteen-protected-four-four-neutral-complementary-literal-complete"/"check.py"
spec=importlib.util.spec_from_file_location("fixed_honest_geometry",source)
fixed=importlib.util.module_from_spec(spec);spec.loader.exec_module(fixed)
K,geometry,bary,orbits,P0,T,degdrop,prod=[getattr(fixed,x) for x in ('K','geometry','bary','orbits','P0','T','degdrop','prod')]

def affine_ratio(H):
    # Four honest values proportional to k_i/(constant-r or s_i-r).
    v,s,G,beta,N,B,E=H;D=range(1,5);k=[N[i][0] for i in range(5)]
    def equations(h):
        R={j:h[j]*sum((N[j][i]*k[i]*prod((h[t] for t in D if t!=i),start=P0(1))
                for i in D),P0(0))/k[j] for j in D}
        return [(s[2]-s[1])*(R[j]-R[1])-(s[j]-s[1])*(R[2]-R[1]) for j in (3,4)]
    f,g=equations([P0(1)]*5);assert f or g
    f,g=equations([P0(x)-T for x in s])
    assert degdrop(f.gcd(g),[P0([-s[i],1]) for i in D]).degree()==0

def first_thirteen(H,q):
    v,s,G,beta,N,B,E=H;D=range(1,5);k=[N[i][0] for i in range(5)]
    weights=[K(0)]+[bary(i,D,s)/k[i] for i in D]
    obs=[sum(E[j][i]*k[i]*beta[i]/beta[j] for i in D) for j in range(5)]
    Z=lambda g:sum(weights[i]*(s[i]-s[q])*g[i] for i in D)
    assert Z(obs) # a zero at the first honest successor fails the true h(s-sq) test
    U0=[sum(N[j][i]*k[i] for i in D) for j in range(5)]
    U1=[G[i]*(v[i]-v[0]) for i in range(5)];assert Z(U1)
    U=[a-b*Z(U0)/Z(U1) for a,b in zip(U0,U1)];assert U[q]
    # First successor raw, so its advance is zero, not just eliminated by the clock mark.
    weights[q]=-sum(weights[i]*U[i] for i in D if i!=q)/U[q]
    assert weights[3] and weights[4];y,x=s[3:];scale=-beta[4]*x*x/weights[4]
    h=[scale*i for i in weights];chi=-beta[3]*y*y/h[3];tau=(chi-1)*x/(2*(y-x))
    z=s[2];p=(beta[2]*z*z+h[2])/2
    e=z/3+tau*(2*y/(3*x)-1)*(z-x);r=beta[2]*z**3/3+h[2]*e
    Dd=(r-x*p)/(y-x);Me=p-Dd
    assert h[3]*Dd/(beta[3]*y)-x*Me-h[2]*tau*(z-x)

def two_late_q(H,q):
    v,s,G,be,N,B,E=H;P=[i for i in range(1,5) if i!=q];i,j,k=P
    c=[N[j][0]*N[k][q]-N[k][0]*N[j][q],N[k][0]*N[i][q]-N[i][0]*N[k][q],N[i][0]*N[j][q]-N[j][0]*N[i][q]]
    assert all(c) # in particular the two fixed primitive columns cannot have a common ratio
    b=[bary(i,P,s)/x for i,x in zip(P,c)]
    assert sum(w*sum(N[i][j]*f for j,f in zip(P,b)) for i,w in zip(P,c))

for pi in orbits():
    H=geometry(pi);affine_ratio(H)
    for q in range(1,5):first_thirteen(H,q);two_late_q(H,q)
    print('PASS',''.join(map(str,pi)),'one-exterior affine test; 4 honest/4 raw first-at-13; 4 two-late-q tests')
