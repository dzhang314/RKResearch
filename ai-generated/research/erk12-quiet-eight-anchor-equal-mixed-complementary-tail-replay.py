"""Quiet eight equal mixed, true complementary tail: the e-free ordinary row."""
from itertools import permutations
from sympy import Poly, Rational, factor, symbols

Y,a,d=symbols("Y a d")
U=Y*(1-Y)
D5=132*Y**5-330*Y**4+300*Y**3-120*Y**2+20*Y-1
O=lambda j:Rational(1,2**(2*j+3)*(2*j+3)*(2*j+5))-(Rational(1,4)-d)*Rational(1,2**(2*j+1)*(2*j+1)*(2*j+3))
odd=66*d*d-18*d+1
assert factor(279417600*(O(1)*O(3)-O(2)**2)-odd)==0
assert factor(D5-(2*Y-1)*odd.subs(d,U))==0
delta=a*(4-3*a)/6
S4=(delta-U)*(a*(1-a)-U)
def integral(f):
    q=Poly(f,Y).integrate()
    return q.eval(1)-q.eval(0)
m0,m1,m2=(integral(U**j*S4) for j in (1,2,3))
D8=Poly(m0*m2-m1*m1,a).clear_denoms()[1].primitive()[1]
assert D8.degree()==8 and D8.is_irreducible
p,ar=113,58
def red(q):
    q=Rational(q)
    return int(q.p)*pow(int(q.q),-1,p)%p
def dv(x,y):return x*pow(y,-1,p)%p
assert red(D8.LC())==90 and red(D8.eval(ar))==0
au=red(m0.subs(a,ar))
ga=dv(red(m1.subs(a,ar)),au)
assert ga==94
assert Poly(Y*Y-Y+ga,Y,modulus=p)==Poly((Y-12)*(Y-102),Y,modulus=p)
nodes=[(1-ar)%p,12,102]
assert nodes==[56,12,102]
m=red(2-Rational(3,2)*ar)
assert m not in (0,1,2)
L=lambda z:dv(z*(z-1)**2,4)
M=lambda z:dv(z*z*(6*z*z-15*z+10),120)
J=lambda z:(z*z-dv(3*z-m,2*(2-m)))%p
results=[]
for live11 in (False,True):
    out=[]
    for c,g in permutations(nodes,2):
        C,G=dv(c,ar),dv(g,ar)
        assert (C-m)*(C-1)*C*G*(G-C)*(G-1)*(G-m)*J(C)*J(G)*J(0)*J(1)%p
        P=lambda z:(z-G)*J(z)%p
        n=(-6*C*C+9*C-1+dv(1-dv(P(C),P(1)),1-C))%p
        B=(C-G)*(C-m)%p
        T=dv(n,30*(1-C)*P(C))
        if live11:
            lam=dv(30*B,n)
            D=2*C-G-m+4*(m-1)*(C-G)
            q=dv(B*L(C)+lam*(C-1)*M(C),D+lam*(C-1))
            w=dv(T,q-M(C))
        else:
            lam=-dv(B*L(C),(C-1)*M(C))
            D=2*C-G-m+dv(B*(C-1)*(C-dv(1,2)),L(C))
            q=dv(B-dv(lam*n,30),D+lam*(C-1))
            w=dv(dv(q,P(C))-T,M(C))
        def mu(j):
            return (120*T+w*C**j-(dv(4,C*P(0)) if j==0 else 0)
                    +dv(4*(j+1),(1-C)*P(1))
                    +dv(4*(C**j-120*M(C)),C*(C-1)**2*P(C)))%p
        out.append(sum(k*ar**j*mu(j)
                       for j,k in enumerate([-1,20,-120,300,-330,132]))%p)
    assert all(out)
    results.append(out)
assert results==[[1,52,91,15,42,29],[6,27,8,45,53,106]]
print("quiet eight equal mixed complementary tail",p,ar,au,ga,results)
