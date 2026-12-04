"""Construct the candidate quartic in the exact common degree-eight field."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1] /
        'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from lobatto import K, roots, monic, ev, J, mod
from polynomial import P0, T, ONE, degdrop

def spectrum(later,earlier):
    a=1-roots[later]; p=monic(1-r for k,r in enumerate(roots) if k not in (later,earlier))
    E=J([K(0)]+p,a)/(a*ev(p,a)); O=(J(p,a)-E*ev(p,a))/p[0]
    assert E
    m=[a**(k+1)/(k+1)-E*a**k-(O if k==0 else 0) for k in range(5)]
    q=[m[1]*m[3]-m[2]**2,m[1]*m[2]-m[0]*m[3],m[0]*m[2]-m[1]**2]
    assert q[2] and all(not sum(m[k+j]*v for j,v in enumerate(f)) for f in (p,q) for k in (0,1))
    U,V=P0(p),P0(q); P=2*U+T**3; Q=2*V; L=P0(p[:2]); H=P0(q[:2])
    D=P*H-Q*L; N=Q*p[0]-P*q[0]
    assert D.gcd(N)==T
    rhs=(P*N**2-L*N*D-p[0]*D**2).gcd(Q*N**2-H*N*D-q[0]*D**2)
    g=degdrop(rhs,[T,N,D,N-D,U,V]); g=g/g.c[-1]
    assert g.degree()==4
    dg=P0([c*(i+1) for i,c in enumerate(g.c[1:])]); assert g.gcd(dg)==ONE
    Z=T*N; dx=D*V; X=U*D*q[2]-(p[2]+T)*dx-Z*V
    # z=Z/D, x=X/dx. The following are nonzero throughout the entire quartic.
    def homog(f,x,d):return sum(c*x**k*d**(len(f)-1-k) for k,c in enumerate(f))
    for guard in [T,N,D,D-N,U,V,X,dx,T*dx-X,Z*V-X,
                  T-a,Z-a*D,X-a*dx,homog(p,X,dx),homog(p,Z,D)]:
        assert g.gcd(guard)==ONE
    return a,p,E,m,q,D,N,g
