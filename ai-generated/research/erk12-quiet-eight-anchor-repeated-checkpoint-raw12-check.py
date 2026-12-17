"""Two repeated-checkpoint ERK12 exclusions, sharing the pinned ordinary provider."""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from sys import argv
from sympy import Poly, cancel, groebner, prod, symbols

if not __debug__:
    raise SystemExit('Run without Python -O.')
assert len(argv) in (1, 2)

provider=Path(argv[1]) if len(argv)==2 else Path(__file__).with_name('erk12-quiet-eight-anchor-two-active-exclusion.py')
assert sha256(provider.read_bytes()).hexdigest()=="480b578abe8a6066969d964da8d673bc79b8c986becbeb7aec9acbf5e3064000"
old=run_path(str(provider))

def padded_sylvester(first, second, reduce):
    """Keep the declared degrees even when leading coefficients vanish."""
    m, n = len(first)-1, len(second)-1
    matrix = [[0]*(m+n) for _ in range(m+n)]
    for j in range(n):
        matrix[j][j:j+m+1] = first[::-1]
    for j in range(m):
        matrix[n+j][j:j+n+1] = second[::-1]
    @lru_cache(None)
    def det(i, columns):
        if not columns:
            return 1
        return reduce(sum((-1)**j*matrix[i][v]*det(i+1, columns[:j]+columns[j+1:])
                          for j,v in enumerate(columns) if matrix[i][v]!=0))
    return det(0, tuple(range(m+n)))

def quiet_living11():
    Y,a,m,p,B,B0,reduce=(old[k] for k in ("Y","a","m","p","B","B0","reduce"))
    z=symbols("z")
    L=z*(z-1)**2/4
    M=z*z*(6*z*z-15*z+10)/120
    Q=(z-m)*L-M
    def I(f):
        return sum(c*z**(j+1)/(j+2) for (j,),c in Poly(f,z).terms())
    def interp(phi):
        q=cancel(phi/Q)
        return cancel(((m-z)*q.subs(z,1)+(z-1)*q.subs(z,m))/(m-1))
    f1,f2=I(Q),I((z-m)*L)
    w1,w2=interp(f1),interp(f2)
    k=(z-m)/(4*(m-1))
    F=(6*m*m-4*m-4)*z*z+(-18*m**3+29*m*m-14*m+5)*z+3*m*(m-1)*(6*m-5)
    assert cancel(w1*(f2-k*Q)-(w2-k)*f1
                  -z*(z-m)**2*(z-1)*F/(48*(m-1)*(6*m*m-15*m+10)))==0

    # Preserve padded degree 2 on both rows, including a zero ordinary cross product.
    early=[reduce(v) for v in B[0,:].applyfunc(reduce).cross(B[3,:].applyfunc(reduce))]
    marked=[reduce(a*a*3*m*(m-1)*(6*m-5)),
            reduce(a*(-18*m**3+29*m*m-14*m+5)),reduce(6*m*m-4*m-4)]
    P=padded_sylvester(early, marked, reduce)
    terms=len(Poly(P,a,m).terms())
    assert p==101 and terms==59
    assert list(groebner([*B0,P],a,m,order="grevlex",modulus=p))==[1]
    print("quiet eight repeated equal quiet living11",p,terms,"unit")

def active_living11():
    Y,a,m,p,H2,G,B0,Q,reduce=(old[k] for k in ("Y","a","m","p","H2","G","B0","Q","reduce"))
    assert p==101

    def D(y):return 132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
    def M(y):return y*y*(6*y*y-15*a*y+10*a*a)/120
    v,w=reduce(M(m*a)*D(a)),reduce(M(a)*D(m*a))
    d,n=reduce(v-w),reduce(a*(m*v-w))
    k,r=Q[2],Q[1]
    marked=Poly((Y*d-n)*(2*Y*k+r)*H2+
                (d-n)*((1+Y)*k+r)*H2.subs(Y,1)*(D(Y)+(Y-1)*D(Y).diff(Y)),Y)
    assert marked.degree()==6
    F=[reduce(marked.nth(j)) for j in range(7)]

    # Padded degree (2,6); no normalization of the old row cross product.
    T=padded_sylvester(Q, F, reduce)
    terms=len(Poly(T,a,m).terms())
    assert terms==59
    assert list(groebner([*B0,T],a,m,order="grevlex",modulus=p))==[a-18,m+23]

    # The single modular point must hold at every place of the actual field.
    fac=G.factor_list()[1]
    assert [(f.degree(),e) for f,e in fac]==[(1,1),(29,1),(60,1)]
    assert G.monic()==prod(f for f,e in fac).monic()
    assert all(f.is_irreducible for f,e in fac)
    assert [sha256(",".join(map(str,f.all_coeffs())).encode("ascii")).hexdigest() for f,e in fac]==[
        "c76a7c7327019260edb3b83d6468480a0a59447759233ffc5da70f6c737e5e43",
        "6e427743c7d62e48d41d5b6f60c22b278967fa92b8eb53551b6df4927769f885",
        "f24a548ddbb42e2e538cdbeec5b9651440f56c6f871e10b25420a1d131dfd4b9",
    ]
    checks=[]
    for f,e in fac:
        h=Poly(f.as_expr(),m,modulus=p)
        assert h.degree()==f.degree()
        v=int(h.eval(78))%p
        dv=int(h.diff().eval(78))%p
        checks.append((f.degree(),v,dv))
    assert checks==[(1,54,2),(29,0,86),(60,0,10)]
    print("quiet eight repeated active living11 raw12",p,terms,[18,78],checks,"all places")

quiet_living11()
active_living11()
