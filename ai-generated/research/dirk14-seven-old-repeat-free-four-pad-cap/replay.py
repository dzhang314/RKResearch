"""Exact rational quotient audit of the repeat-free four-pad lemma."""
from flint import fmpq as q,fmpq_poly as Poly,fmpq_mat as Mat
U=Poly([0,1])
Y=U*U
B=Y-1
I=lambda p:sum((a/(i+1)for i,a in enumerate(p.coeffs())if not i%2),q(0))
def invmap(A,L):
    d=L.degree()
    C=Mat([[((A*U**k)%L)[j]for k in range(d)]for j in range(d)])
    assert C.det()
    def go(p):
        p=p%L
        v=C.solve(Mat([[p[j]]for j in range(d)]))
        return Poly([v[j,0]for j in range(d)])
    return go

def proof(L,oldlive):
    H=B*L
    assert L.degree()==9 and H.degree()==11
    assert H.gcd(H.derivative()).degree()==0 and all(I(U**j*H)==0 for j in range(3))
    kap=Poly([I(Poly(H.coeffs()[i+1:]))for i in range(H.degree())])
    assert L.gcd(kap).degree()==0
    assert bool(kap(1))==oldlive and bool(kap(-1))==oldlive
    base=invmap(kap,L)
    vs=[base(U**i)for i in range(3)]
    A,B0=[[p[j]for p in vs]for j in (7,8)]
    p1=Poly([A[1]*B0[2]-A[2]*B0[1], A[2]*B0[0]-A[0]*B0[2],
             A[0]*B0[1]-A[1]*B0[0]])
    assert p1 and p1.degree()<=2
    M=base(p1)
    assert M.degree()<=6 and (M*kap-p1)%L==0
    u=q(1,7)
    assert H(u) and -1<u<1
    pol=B*(U-u)**2
    assert I(pol)==-q(2,15)-q(2,3)*u*u and I(pol)<0
    J=(pol.integral()(1)-pol.integral())/2
    assert J(1)==0 and J(-1)==I(pol)
    # The two top Lagrange coefficients vanish in literal rational arithmetic.
    assert (p1*J%H)[10]==0
    Hp=H.derivative()
    wminus=kap(-1)/Hp(-1)
    error=wminus*M(-1)-p1(-1)/Hp(-1)
    assert I(M*J)==error*I(pol)
    assert error
    Q10=H//(U-1)
    assert Q10.degree()==10 and (p1*M%Q10)[9]==0
    # No division by the old endpoint's cardinal numerator or its weight.
    assert I((1-U)*M*M)>0 and I((1-U)*M*M)==2*M(-1)*error

a,b,c=q(25,81),q(9,121),q(1,9)
L0=U*(Y-a)*(Y-b)*(Y-c)
den=I(U*B*L0)
assert den
delta=I(U*B*L0*Y)/den
assert delta==q(965,1287)
proof(L0*(Y-delta),True)
print("Exact nine-site quotient with live endpoint weights: P2 marker, P6 interpolant, both forced endpoint identities.")
P0,P1=Poly([1]),U
for j in range(1,9):
    P0,P1=P1,((2*j+1)*U*P1-j*P0)/(j+1)
proof(P1/P1[9],False)
print("Independent zero-endpoint-weight case: the same strict positive-square obstruction with no endpoint divisor.")
