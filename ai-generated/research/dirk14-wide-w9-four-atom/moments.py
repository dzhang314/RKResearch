"""Exact rational normalized quartic-height scalar moment coefficients."""
from functools import cache
from sympy import Poly,QQ,cancel,jacobi,symbols
B,Y,S=symbols("b Y sigma")
F=QQ.frac_field(B)
p=Y*(Y**3-Y**2+B*Y-B**2/(9*(1-2*B)))
q=Poly(cancel(p/Y),Y,domain=F)
j=Poly(p,Y,domain=F).integrate()
theta=B/(3*(4*B-1))
t=B*(22*B-7)/(15*(3*B-1)*(4*B-1))
@cache
def shape(n):
    if n not in (6,7):raise ValueError(n)
    extra=Y-t if n==7 else 1
    h=Poly((Y-theta)*extra,Y,domain=F)*j
    u=h.invert(q)
    z=theta**2/(p.subs(Y,theta)*j.eval(theta)*(theta-t if n==7 else 1))
    v=[]
    for k in range(n+1):
        v.append(cancel((u*Poly(Y**(k+1),Y,domain=F)).rem(q).nth(2)+theta**k*z))
    return tuple(v)
@cache
def G(k):
    return Poly(jacobi(k,1,1,2*S-1),S).monic()
def scaled(k,n):
    m=shape(n)
    return Poly(sum(G(k).nth(i)*m[i]*S**i for i in range(k+1)),S,domain=F)
def primitive(k,n):
    _,p=scaled(k,n).clear_denoms(convert=True)
    a=Poly(0,B)
    for w in p.all_coeffs():a=a.gcd(Poly(w,B))
    return Poly(cancel(p.as_expr()/a.as_expr()),B,S,domain=QQ).as_expr()
