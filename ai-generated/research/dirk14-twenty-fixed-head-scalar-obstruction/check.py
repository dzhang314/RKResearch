"""Whole-algebra, not single-residue, fixed-head incompatibility certificate."""
from pathlib import Path
import sys
from flint import nmod, fmpq
import sympy as S

HERE = Path(__file__).resolve().parent
RESEARCH = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parent
prefix = RESEARCH / "dirk14-paid-high-reverse-eleven"
if not prefix.exists():
    prefix = HERE.parent / prefix.name
sys.path.insert(0, str(prefix))
import reverse as r
from exact_tower import Field, Elt, Poly, prod

class Prime:
    def __init__(self, p):
        self.p = p

    def __call__(self, a):
        if isinstance(a, nmod):
            assert a.modulus() == self.p
            return a
        z = a if isinstance(a, fmpq) else fmpq(str(a))
        return nmod(int(z.numerator),self.p)/nmod(int(z.denominator),self.p)

def reduction(a,T):
    if not isinstance(T,Field):
        assert not isinstance(a,Elt)
        return T(a)
    if isinstance(a,Elt) and a.K.name==T.name:
        return Elt(T,reduction(a.a,T.base),reduction(a.b,T.base))
    return Elt(T,reduction(a,T.base),T.base(0))

def test(p):
    assert S.isprime(p)
    F=Prime(p)
    for E in [r.K,r.V,r.H]:
        F=Field(F,reduction(E.r,F),reduction(E.s,F),E.name)
    F=Field(F,-reduction(r.co1,F),-reduction(r.co0,F),"second")
    t2=F.gen
    ev=lambda pol:Poly(F,[reduction(q,F) for q in pol.c])(t2)
    h2=ev(r.p)+(ev(r.NN)/ev(r.dn))*ev(r.M)
    # These are the prescribed proper labels prior to the last paid high row.
    ids=[3,2,4,5,6,7]
    yy=[reduction(r.y[i],F) for i in ids]+[reduction(r.t,F),t2]
    hh=[reduction(r.h[i],F) for i in ids]+[reduction(r.am,F),h2]
    hh[0]=hh[0]/2
    mu=reduction(r.mu,F)
    ll=[y*(1+mu*y)/(h*prod(y-z for j,z in enumerate(yy) if i!=j))
        for i,(y,h) in enumerate(zip(yy,hh))]
    X=S.Symbol("X")
    def jac(j):
        p=S.Poly(S.jacobi(j,1,1,2*X-1),X)
        return Poly(F,[F(str(p.nth(k)))*
                       sum(l*y**k for y,l in zip(yy,ll))
                       for k in range(j+1)])
    a,b=jac(5),jac(6)
    assert a.deg()==5 and b.deg()==6
    # Coefficient columns of (u,v) -> u F5 + v F6, with deg u<6 and deg v<5.
    col=[[F(0)]*i+f.c+[F(0)]*(10-i-f.deg())
         for f,n in [(a,6),(b,5)] for i in range(n)]
    mat=[list(x) for x in zip(*col)]
    det=F(1)
    for i in range(11):
        for j in range(i,11):
            try:
                v=1/mat[j][i]
                break
            except ZeroDivisionError:
                continue
        else:
            raise ZeroDivisionError("no unit eliminant pivot")
        if i!=j:
            det=-det
            mat[i],mat[j]=mat[j],mat[i]
        det=det*mat[i][i]
        row=[v*a for a in mat[i][i:]]
        for j in range(i+1,11):
            v=mat[j][i]
            mat[j][i:]=[a-v*b for a,b in zip(mat[j][i:],row)]
    def norm(v):
        if not isinstance(v,Elt):
            return int(v)
        a,b=v.a,v.b
        return norm(a*(a+b*v.K.r)-b*b*v.K.s)
    nm=norm(det)
    assert nm!=0
    print("Prime",p,"dimension 16; Sylvester eliminant norm =",nm)

if __name__=="__main__":
    for p in list(S.primerange(1009,1200)):
        try:
            test(p)
            break
        except ZeroDivisionError as ex:
            print(p,repr(ex))
    else:
        raise RuntimeError("no good prime")
