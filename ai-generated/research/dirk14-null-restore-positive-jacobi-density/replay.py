"""Exact rational monic Jacobi and scalar-density elimination receipts."""
from sympy import Matrix, Poly, Rational as Q, cancel, diff, expand, jacobi, symbols

x,b,c=symbols("x b c")
w=x*(1-x)
integ=lambda p: Poly(p,x).integrate().eval(1)
G=[Poly(jacobi(n,1,1,2*x-1),x).monic().as_expr()for n in range(8)]
monic6=x**6-3*x**5+Q(45,13)*x**4-Q(25,13)*x**3+Q(75,143)*x*x-Q(9,143)*x+Q(1,429)
assert G[6]==monic6
g=x**6-Q(24,7)*x**5+Q(60,13)*x**4-Q(40,13)*x**3+Q(150,143)*x*x-Q(24,143)*x+Q(4,429)
assert all(integ(x**(j+2)*g)==0 for j in range(6))
assert cancel(-diff((1-x)*G[6]/7,x)-g)==0
print("both conventional old primitive feet factor through the monic shifted (1,1) Jacobi polynomial")

for n in (5,6,7):
    ps=G[:n+1]
    Gram=Matrix([[integ(w*a*b)for b in ps]for a in ps])
    assert Gram.is_diagonal() and all(a>0 for a in Gram.diagonal())
    mus=symbols(f"m:{n+1}")
    R=sum(m*gg/gm for m,gg,gm in zip(mus,ps,Gram.diagonal()))
    assert all(expand(integ(w*R*gg)-mu)==0 for gg,mu in zip(ps,mus))
    if n==5:
        T=G[6]-b*R
        assert Poly(T,x).LC()==1 and Poly(T,x).degree()==6
        assert all(expand(integ(w*T*gg)+b*mm)==0 for gg,mm in zip(ps,mus))
    else:
        top=11-n
        R=R.subs(dict.fromkeys(mus[top+1:],0))
        assert Poly(R,x).LC()==mus[top]/Gram[top,top]
        T=R/Poly(R,x).LC()
        assert Poly(T,x).degree()==top and Poly(T,x).LC()==1
        assert all(cancel(integ(w*T*gg)-mu/Poly(R,x).LC())==0
                   for gg,mu in zip(ps[:top+1],mus[:top+1]))
        assert all(integ(w*T*gg)==0 for gg in ps[top+1:])
print("five/six/seven contacts: positive Gram, exact monic densities, and zero/one/three higher Jacobi tests")

Phi=(x-1)*(x-b)*(x-c)
J=Poly(Phi**2,x).integrate().as_expr()
H=lambda r: (1-r)*G[6].subs(x,r)/7
R=(J.subs(x,1)-J.subs(x,c))*H(b)-(J.subs(x,1)-J.subs(x,b))*H(c)
# Factored identity suffices with distinct roots; no floating Jacobi solve.
Gr=Poly(G[6],x)
assert Gr.count_roots(0,1)==6 and Gr.gcd(Gr.diff()).degree()==0
assert 0==Poly(Poly(R,b).rem(Poly(G[6].subs(x,b),b)).as_expr(),c).rem(Poly(G[6].subs(x,c),c)).as_expr()
print("all fifteen distinct interior Jacobi pairs are simultaneously exact old-orientation zeros")
