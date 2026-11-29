import sympy as S
from itertools import combinations
x,s=S.symbols('x s')
Q=S.Rational
P=-105*x*(66*x**4-132*x**3+84*x**2-18*x+1)/8
e=Q(1,2);ve=Q(1075,256);H=73788*x**6-241164*x**5+303534*x**4-184128*x**3+54936*x**2-7266*x+301;Z=(x-e)*H
V=S.Poly(P+(ve-P.subs(x,e))*H/H.subs(x,e),x)
V2=S.Poly(V.as_expr()*x*x,x).rem(S.Poly(Z,x))
def coords(p,den):
 w=S.Poly(p,x).rem(S.Poly(den,x));return [w.nth(i)for i in range(S.degree(den,x))]
G=4*x*(x-s)*(x-3*s/2)*(x-2*s)
def mat(t,sub=None):
 B=G.subs(s,t); z=[*[(B*x**i)for i in range(5)],V.as_expr(),x*V.as_expr()]
 if sub=='six':z=[*z[:4],*z[5:]]
 if sub=='another':z=[*z[:4],*z[5:],V2.as_expr()]
 den=H if sub=='six'else Z
 return S.Matrix([coords(v,den)for v in z])
def detpoly(n,sub=None):
 pts=[(j,mat(j,sub).det(method='domain-ge'))for j in range(n+1)];P=S.Poly(S.interpolate(pts,s),s)
 assert P.eval(n+1)==mat(n+1,sub).det(method='domain-ge')
 return P.clear_denoms()[1].primitive()[1]
if __name__=='__main__':
 f=detpoly(15);print('obstruction poly',S.factor(f.as_expr()),flush=True);p=detpoly(12,'six');print('regular minor',S.factor(p.as_expr()),flush=True);g=detpoly(12,'another');print('second',S.factor(g.as_expr()),'gcd',S.factor(S.gcd(f,g).as_expr()),flush=True)
 print('real roots',f.intervals(eps=Q(1,10000)),flush=True)
