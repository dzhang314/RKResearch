"""Exact scalar ingress and two causal support tests for a live center pair."""
from flint import fmpq as q,fmpq_poly

X=fmpq_poly([0,1])
ZERO=fmpq_poly()
ONE=fmpq_poly([1])

def I(f):
    return sum((a/(i+1) for i,a in enumerate(f.coeffs()) if not i%2),q(0))

def J(f):
    p=fmpq_poly([0]+[v/(i+1) for i,v in enumerate(f.coeffs())])
    return p-p(-1)

def ypoly(f):
    return sum((a*X**(2*i)for i,a in enumerate(f.coeffs())),ZERO)

def det(m):
    return sum(m[0][i]*(m[1][j]*m[2][k]-m[1][k]*m[2][j])
               for i,j,k in ((0,1,2),(1,2,0),(2,0,1)))


def replay():
    a=q(3,7)
    P=X**3-q(15,13)*X**2+q(45,143)*X-q(2993,143000)
    Q,rem=divmod(P,X-q(1,10))
    assert not rem
    assert Q(q(1,4))>0 and Q(q(7,25))<0
    assert Q(q(39,50))<0 and Q(q(4,5))>0
    assert 0<q(1,10)<q(1,4)<q(7,25)<a<q(39,50)<q(4,5)<1
    assert all(P(z)for z in (0,1,a,q(1,25),q(9,25),q(3,5)))

    P2=ypoly(P)
    H=X*(X**2-1)*(X**2-a)*P2
    assert H.degree()==11 and H.gcd(H.derivative()).degree()==0
    assert all(not I(X**j*H)for j in range(3))
    # At any scalar node y, this divided-difference integral is
    # the cardinal weight numerator with denominator H'(y).
    W=sum((cs*sum((I(X**j)*X**(k-1-j)for j in range(k)),ZERO)
           for k,cs in enumerate(H.coeffs()) if k),ZERO)
    assert W(0) and W(-1) and W(1) and W.gcd(H).degree()==0

    # The first active proper clock can be either root of this
    # quadratic in c; both give a real live three-mode restore pivot.
    sig=[X*(X-1)*(X**i-q(6,(i+2)*(i+3)))for i in range(1,4)]
    u,v=q(1,5),q(2,5)
    piv=det([[p(u),p(v),p]for p in sig])
    guard=(2*X-1)**2-a
    assert piv.gcd(guard).degree()==0

    # The first three proper rows are the two first-pair members
    # and one center. The later seven available positions contain
    # the second center and the six remaining symmetric sites.
    Z0=(1-X**2)*X*(X**2-a)
    Z1=X*Z0
    lc=P2/P(0)
    assert lc(0)==1
    assert not I(Z0) and not I(Z1)
    assert J(Z0)==-(X**2-1)**2*(X**2-q(1,7))/6
    assert not I(ypoly((X-1)**2*(X-q(1,7))*P))
    assert not I(J(lc)*Z0) and not I(J(lc)*Z1)

    print("Three simple positive cubic roots: 1/10, (1/4, 7/25), (39/50, 4/5).")
    print("Eleven distinct scalar sites, nonzero cardinal weights, all three hull moments exact.")
    print("Three-mode first restore determinant live, with both zero-helper sites distinct.")
    print("Both exact seven-site center support numerators vanish.")


if __name__=="__main__":
    replay()
