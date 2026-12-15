"""Exact e=f=0 obstruction in the shifted-Legendre chart."""
from sympy import Matrix, QQ, ZZ, Rational, groebner
from sympy.polys.rings import ring

M = Matrix(5, 5, lambda i,j: Rational(1,(i+j+3)*(i+j+4))).inv()

def equations(K, y):
    R,z,r = ring('z,r',K)
    q = 6*r*r-15*r+10
    k = r**3*q
    def c(a): return K.convert(a)
    # V=(t-y)h with a common nonzero r(r-1)z^2 removed.
    m = [(j*(r**(j-1)-k)*z**j).exquo(r*(r-1)*z*z) for j in range(2,7)]
    v = [sum(c(M[i,j])*m[j] for j in range(5)) for i in range(5)]
    E0 = sum(v[i]*y**i for i in range(5))
    # h is the synthetic division quotient, used together with E0=0.
    h = [sum(v[i]*y**(i-j-1) for i in range(j+1,5)) for j in range(4)]
    T = [0,-1,20*z,-120*z**2,300*z**3,-330*z**4,132*z**5]
    nu = sum(i*T[i]*(r**(i-1)-k) for i in range(1,7))
    v0 = nu.exquo(r-1)
    D = (q+1)*v0+q*(r-1)**2
    S = (q+r)*v0+(1+r)*q*(r-1)**2
    P = r*q*(r-1)**2
    def J(a):
        return [R.zero]+[b*c(QQ(1,i+1)) for i,b in enumerate(a)]
    G = J([0,r*P,-(r*S+(1+r)*P),r*D+(1+r)*S+P,-((1+r)*D+S),D])
    H = [0,0,0,10*r,-(15*r+5),6*r+9,-4*R.one]
    def moment(a):
        # z^7 integral of (1-t) h(t) A(t/z).
        return sum(b*z**(7-i)*sum(h[j]*c(QQ(1,(i+j+1)*(i+j+2)))
                   for j in range(4)) for i,b in enumerate(a) if b)
    return R,z,r,(E0,moment(J(G)),moment(J(H)))

R,z,r,(E0,E1,E2)=equations(QQ,QQ.zero)
Z,zz,rr=ring('z,r',ZZ)
def integral(f): return f.clear_denoms()[1].set_ring(Z).primitive()[1]
a,b,c=map(integral,(E0,E1,E2))
A=a.resultant(b); B=a.resultant(c)
q=A.ring.gens[0]
assert A.gcd(B).primitive()[1] == q**14*(q-2)**3*(2*q-1)**4*(3*q*q-3*q-1)**4
h=(r-2)*(2*r-1)*(3*r*r-3*r-1)
G=groebner([h.as_expr()]+[f.rem(h).as_expr() for f in (E0,E1,E2)], *R.symbols, domain=QQ)
assert G.reduce(z.as_expr())[1]==0
print('PASS: the first numerical-zero receiver cannot be the equal fifth/sixth comparison clock')
