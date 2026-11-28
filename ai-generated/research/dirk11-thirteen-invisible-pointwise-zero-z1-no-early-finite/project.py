"""Two exact guarded Jacobi projections, each over an irreducible degree 24 field."""
import sympy as S
X,z,u=S.symbols("X z u")
J4=lambda t:42*t**4-84*t**3+56*t*t-14*t+1
J5=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)
assert S.Poly(J4(X),X).gcd(S.Poly(J5(X),X)).is_one
H,rem=S.div(J5(z*X)*J4(z)-J4(z*X)*J5(z),X-1,X)
assert rem==0
assert S.expand(S.Poly(H,X).LC()-132*z**5*J4(z))==0
def solve(a,b,deg,zero_power,jpower,what):
    raw=S.Poly(S.resultant(a,b,u),z,domain=S.QQ)
    fs=raw.factor_list()[1]
    assert raw.degree()==deg
    assert [(q.degree(),e) for q,e in fs]==[(1,zero_power),(4,jpower),(24,1)]
    assert fs[0][0].monic()==S.Poly(z,z,domain=S.QQ)
    assert fs[1][0].monic()==S.Poly(J4(z),z,domain=S.QQ).monic()
    D=fs[2][0].monic()
    assert D.is_irreducible
    for n in [2,1]:
        q,t=a.pdiv(b)
        assert t.degree()==n
        assert b.LC()**(a.degree()-b.degree()+1)*a==q*b+t
        g,t=t.primitive()
        assert S.gcd(S.Poly(g,z,domain=S.QQ),D).is_one
        a,b=b,t
    n0,n1=(S.Poly(b.nth(i),z,domain=S.QQ).rem(D) for i in range(2))
    assert S.gcd(n1,D).is_one
    print(what,": resultant degree",deg,", irreducible D24 and unique guarded linear recovery",flush=True)
    return D

m=X*X+u*X-(5*u+3)/10
Q=S.Poly(S.rem(H,m,X),X,domain=S.QQ[z,u])
a,b=[S.Poly(Q.nth(i)/z**(i+1),u,domain=S.QQ[z]) for i in range(2)]
D1=solve(a,b,45,9,3,"old numerical ghost alias")
C,rr=S.div(H,X-u,X)
assert S.expand(rr-H.subs(X,u))==0
I=S.integrate(X*C,(X,0,1))
a=S.Poly(H.subs(X,u)/z,u,domain=S.QQ[z])
b=S.Poly(I/z,u,domain=S.QQ[z])
D2=solve(a,b,56,16,4,"fourth weighted first support with zero G")
assert D1!=D2
print("The two fields are distinct; no real-root selection is made.",flush=True)
