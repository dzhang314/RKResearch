"""Complete one-parameter rank-three theorem, with original pivot exclusions."""
from contact_poly import coefficients
from contact_box import S,p,b,Y,A,C,I,F
from functools import reduce
from itertools import combinations

def pivots(P):
    δ,q=P
    b0=p(8621,11979)
    assert I(F).subs(b,b0)==0
    assert I(Y*F).subs(b,b0)==-p(9639323,38850771960)
    f=(Y-b)*(Y-C)*(Y-δ)
    j=-(Y-1)**2*(2*Y+1-3*A)/12
    n=S.factor(I(f))
    e=S.factor(-I(f*j))
    m=I(Y*(1-Y)*(Y-A))
    assert m==p(67,4480)
    N,E=(S.cancel(r).as_numer_denom()[0]for r in (n,e))
    assert S.Poly(S.gcd(N,E),b).degree()==0 and not S.cancel(q-m*n/e)
    print("Original scalar pivot zero is incompatible; co-site moment numerator/denominator gcd one.",flush=True)
    # Symbolic continuous moment of the six-tail annihilating test.
    U,v=S.symbols("U v")
    bpoly=(U**2-1)*U*(U**2-A)*(U-v)
    Q=S.integrate(bpoly,U)
    Q=(Q.subs(U,1)-Q)/2
    Iu=lambda g:sum(a/(i+1)for (i,),a in S.Poly(S.cancel(g),U).terms()if not i%2)
    assert not S.cancel(2*Iu(f.subs(Y,U**2)*Q)+m*n+v*I(f*j))
    print("Signed six-tail chronology proves the original co-site affine moment.",flush=True)

def rank(P):
    F,b,δ,u,cm=coefficients(P)
    O,Z=F.one,F.zero
    ell=[cm([Z]*i+[O])for i in range(4)]
    rows=[[ell[i+j][k]for j in range(3)]for i in range(2)for k in range(2)]
    def det(T):
        x,y,z=T
        return x[0]*(y[1]*z[2]-y[2]*z[1])-x[1]*(y[0]*z[2]-y[2]*z[0])+x[2]*(y[0]*z[1]-y[1]*z[0])
    mins=[det([rows[i]for i in I])for I in combinations(range(4),3)]
    assert all(mins)
    g=reduce(lambda a,b:a.gcd(b),(r.numer for r in mins),F.ring.zero)
    pole=(11979*b-8621).numer
    assert g.monic()==(pole**3).monic()
    print("All four actual padded P2 rank minors: exact numerator gcd (11979 b - 8621)^3.",flush=True)
    print("The original degree-thirteen scalar pivot already precludes its sole real root.",flush=True)
