"""Exact quotient audit of the signed rule and action identities in the cap."""
from pathlib import Path
import sys
from flint import arb,fmpq_mat,fmpq_poly
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"dirk14-seven-old-repeated-proper-donor"))
from scalar import exact,real_nodes,U,O,B,I,J,numerator,q

def division_map(W,L):
    n=L.degree()
    M=fmpq_mat([[((W*U**i)%L)[j]for i in range(n)]for j in range(n)])
    assert M.det()
    def quotient(p):
        n0=p%L
        return fmpq_poly([a[0]for a in M.solve(fmpq_mat([[n0[i]]for i in range(n)])).tolist()])
    return quotient

def run():
    fixed,P,H,kap,u,T,L,nn,mu=exact()
    r,s,t,v=fixed
    W=(U-u)*kap
    Q9=(H//(U-1))
    assert H==Q9*(U-1) and Q9.degree()==9
    assert H.gcd(kap).degree()==0 and H(u)
    inverse=division_map(kap,Q9)
    G=fmpq_mat([[-inverse(U**(i+j))[8]for j in range(2)]for i in range(2)])
    # Exact scalar support orthogonality from the Vandermonde top coefficient.
    assert all(not ((U**i*U**j)%Q9)[8]for i in range(2)for j in range(7))
    assert all(I(H*U**i)==0 for i in range(4))
    assert G[0,0]<0<G.det()
    print("The signed scalar rule has exact degree-13 precision and a negative-definite 2D complement.",flush=True)
    roots=real_nodes(P,H,kap,u,fixed)
    P0=[arb(-1),*map(arb,fixed),*roots]
    def ev(p,x):
        a=arb(0)
        for c in p.coeffs()[::-1]:a=a*x+arb(c)
        return a
    vg=[ev(kap,x)/ev(H.derivative(),x)for x in P0]
    assert all(w>0 or w<0 for w in vg)
    assert ['+' if w>0 else '-' for w in vg]==list('+++-++-++')
    Hs=H.derivative()
    for x in [-1,r,s,t,v]:
        assert Hs(x)==(x-1)*Q9.derivative()(x)
        assert (1-x)*(kap(x)/Hs(x))/kap(x)**2==-1/(kap(x)*Q9.derivative()(x))
    print("All nine sites have y<1 and nonzero kappa; the original pooled weights include two exact negatives.",flush=True)

    inv=division_map(W,L)
    w=lambda a:kap(a)/Hs(a)
    ell=lambda y:L(y)/((y-r)*L.derivative()(r))
    qv=[B*(U-u)*(U-r)*U**i for i in range(3)]
    reads=fmpq_mat([[J(p)(u),J(p)(r),I(p)]for p in qv])
    assert reads.det()
    for z in qv:
        f=numerator(L,J(z))
        m=f(r)/L.derivative()(r)
        assert m==w(r)*J(z)(r)+w(s)*ell(s)*J(z)(s)+w(-1)*ell(-1)*I(z)
        for i in range(3):
            p=U**i; K=inv(p)
            for gamma in (0,1):
                A=inv(p*f)[6]+gamma*m
                S=p(s)/W(s)-K(s)-gamma*ell(s)
                tail=w(-1)*(K(-1)-p(-1)/W(-1)+gamma*ell(-1))
                assert A==-p(u)/H(u)*J(z)(u)+gamma*w(r)*J(z)(r)-w(s)*S*J(z)(s)+tail*I(z)
    print("All 18 exact primitive decompositions and the actual r/s cardinal terms agree.",flush=True)
    print("The three integral reads on the quadratic input space are independent.",flush=True)

if __name__=="__main__":
    run()
