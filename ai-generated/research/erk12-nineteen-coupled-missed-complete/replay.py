"""Fixed gates for the two-amplitude affine missed-root extension."""
from itertools import permutations
from flint import nmod_poly, nmod_mat

D_COEFFS=(-1,20,-120,300,-330,132)
PRIMES=(181,479,1013,1549)
def run(p):
    poly=lambda c:nmod_poly(c,p)
    X=poly([0,1])
    J=lambda Q:poly([0]+[int(s)*pow(i+1,-1,p)%p for i,s in enumerate(Q.coeffs())])
    D=poly(list(D_COEFFS));F=X*D; f=J(F); base=(X-1)*F
    roots=sorted(x for x in range(p) if not D(x))
    assert len(roots)==D.degree()==5 and all(D.derivative()(x) and f(x) for x in roots)
    assert set(roots).isdisjoint({0,1})
    l={}; j={}
    for a in roots:
        P,rem=divmod(base,X-a)
        assert not rem and P(a)
        l[a]=P*pow(int(P(a)),-1,p)
        j[a]=J(l[a])
    products=[1,1,1,1]
    for x,th in permutations(roots,2):
        # Full omitted sites, and the genuinely regular three among them.
        Z=[z for z in roots if z!=x]
        A=[z for z in Z if z!=th]
        U={z:j[x](z)-f(z)*j[x](x)/f(x) for z in Z}
        V={z:j[th](z)-f(z)*j[th](x)/f(x) for z in Z}
        assert all(U.values())
        P3, rem=divmod(D,(X-x)*(X-th))
        assert not rem
        P3*=pow(132,-1,p)
        assert P3(th) and all(P3.derivative()(z) for z in A)
        fixed=J(X*(X-x)*P3)(x)
        # When both theta donors are later, their two affine numerator
        # pencils cannot have the same ratio on all four omitted sites.
        diag=nmod_mat([[int(V[z]),int(z*V[z]),int(U[z]),int(z*U[z])]
                       for z in Z],p).det()
        # Use any exact nonzero 2-by-2 minor of the fixed three-site arrays.
        ratios=[int(V[a]*U[b]-V[b]*U[a]) for i,a in enumerate(A) for b in A[i+1:]]
        cin=[int(f(a)*U[b]-f(b)*U[a]) for i,a in enumerate(A) for b in A[i+1:]]
        assert fixed and diag and any(ratios) and any(cin)
        vals=(int(fixed),int(diag),next(r for r in ratios if r),next(r for r in cin if r))
        products=[a*b%p for a,b in zip(products,vals)]
    return tuple(products)
if __name__=="__main__":
    for p in PRIMES:
        print(p,run(p))
