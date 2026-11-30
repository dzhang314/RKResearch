"""Exact actual V7 chronological moment gates for the moved-e degree-seven bank."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(here / "erk12-beta-effective-e-degree-seven"))
from literal7 import *
from physical import mid


def T(j):
    d = (j+1)*(j+2)
    return mul([QF(1),QF(-1)], [QF(k+1,d) for k in range(j+1)])


def moment(f,H):
    """Reference exact on the unique degree-at-most-six remainder."""
    _, f = pdiv(f,H)
    return sum(w / ((j+1)*(j+2)) for j,w in enumerate(f))


def frame(p):
    H = p['H']
    Z = nod([I(0),*(p[k] for k in ('x','y','e','d0','d1'))])
    m = lambda f: moment(f,H)
    return m,Z


def func(m,g,j):
    return m(mul(g,T(j)))


def full_gate(m,Z):
    mm = [m([0]*j+Z) for j in range(7)]
    M = [mm[j:j+4] for j in range(4)]
    K = []
    guards = []
    for i in range(3):
        r,piv = solve_rect(M,[func(m,[0]*i+Z,j) for j in range(4)],4)
        assert all(v.sign() for v in piv)
        K.append(r)
        guards.append(piv)
    a = add(K[1],xy([0]+K[0],-1))
    b = add(K[2],xy([0,0]+K[0],-1))
    return a,b,guards,K


def sylvester(f,g):
    a,b = len(f)-1,len(g)-1
    M = [[I(0)]*k+f+[I(0)]*(b-1-k) for k in range(b)]
    M.extend([[I(0)]*k+g+[I(0)]*(a-1-k) for k in range(a)])
    # Polynomial coefficient rows. An exact full-rank interval Gaussian audit
    # verifies nonzero determinant without slow fixed-size expansion.
    _, piv = solve_rect(M,[I(0)]*(a+b),a+b)
    D = prod(piv,start=I(1))
    assert D.sign() and f[-1].sign() and g[-1].sign()
    return D, piv


def show_fixed(p):
    m,Z = frame(p)
    f,g,gr,K = full_gate(m,Z)
    D, ps = sylvester(f,g)
    print('Exact 4×4 paying matrix pivot floor', min(abs(float(mid(t))) for r in gr for t in r), flush=True)
    print('Two first-new-clock causal polynomials total degrees',len(f)-1,len(g)-1, flush=True)
    print('Absolute Sylvester determinant certificate', (D if D.sign()>0 else -D).show(),
          'pivot floor',min(abs(float(mid(t))) for t in ps),flush=True)
    return f,g,D


def original_v6(p):
    A,c,b,p0,nu,nv=build()
    sx=[0,*range(7,19)]
    old=[I(QF(w))*p['e']for w in weights.split()]
    assert any(old[i].sign()and old[j].sign()and (c[i]-c[j]).sign()
               for i in range(1,7) for j in range(1,i))
    H=p['H']
    Hx=ev(H,c[7])
    assert Hx.sign()
    V6=[];CV6=[];leak=None
    F=shape(A[:19],T6)
    for tau,f in F.items():
        k=size(tau)
        eta=(f[7]-c[7]**(k-1))/Hx if k==6 else I(0)
        assert all(contains0(f[i]-c[i]**(k-1)-eta*ev(H,c[i]))for i in sx)
        assert contains0(dot(old,f[:7])-p['e']**k/k)
        if eta.sign() and leak is None:leak=tau,eta
        V6.append(f)
        CV6.append([a*b for a,b in zip(c[:19],f,strict=True)])
    assert leak
    _,u=solve_rect([f[:12]for f in V6],[I(0)]*len(V6),12)
    _,v=solve_rect(V6+CV6,[I(0)]*(len(V6)+len(CV6)),15)
    assert all(I.box(x).sign()for x in u+v)
    print('Actual 37 V6 lifted profiles, first12 rank12, V6+CV6 rank15, genuine H7:',
          leak[0],leak[1].show(),flush=True)

if __name__=='__main__':
    p=verify()
    show_fixed(p)
    original_v6(p)
    H0=[QF(0),*J6]
    ints=[sum(v/(j+k+1)for k,v in enumerate(H0))for j in range(2)]
    assert ints[0]==ints[1] and ints[0] and ev(H0,QF(1))
    print('Same H terminal-exception scalar integrals',*[str(x)for x in ints],str(ev(H0,QF(1))),flush=True)
