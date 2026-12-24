"""Emit the exact reduced two-clock necessary ideal for Singular.

Pass 0 for rationals or a prime > 13 for modular discovery.
A modular result is not a characteristic-zero certificate.
The saturation guard contains only necessary nonzero factors;
omitted guards deliberately permit extra solutions.
"""
import sympy as s,sys
X,a,x,b,c,t,y,d,w,e=s.symbols('X a x b c t y d w e')
PL=X*(X-a);PR=(X-1)*(X-t);U=PL*(X-b);V=PR*(X-d)
g=s.cancel(s.diff(PL**2*(X-x)*(X-b),X)/PL)
h=s.cancel(s.diff(PR**2*(X-y)*(X-d),X)/PR)
PS=s.Poly(U+c*(g-6*U),X)
equations=s.Poly(PS.as_expr()-V-w*(h-6*V),X).all_coeffs()
D6=s.Poly(s.diff(s.legendre(7,2*X-1),X),X).monic()
D5=s.Poly(s.diff(s.legendre(6,2*X-1),X),X).monic()
T=PS*s.Poly((X-a)*(X-t)*(X-x)*(X-y),X)
tau=D6.nth(5)-T.nth(6)
kappa=D6.nth(4)-tau*D6.nth(5)-T.nth(5)
equations+=s.Poly(T.as_expr()-(X-tau)*D6.as_expr()+kappa*D5.as_expr(),X).all_coeffs()
B=s.Poly(U*V,X)
equations+=s.rem(B-e*D6,PS).all_coeffs()
equations+=[c*B.eval(x)-(6*c-1)*e*D6.eval(x),w*B.eval(y)-(6*w-1)*e*D6.eval(y)]
# Saturate only by genuinely known nonzero factors; use the individual list
# for iterative saturation if a combined degree is too expensive.
guards=[a,x,t,y,a-1,x-1,t-1,y-1,a-x,a-t,a-y,x-t,x-y,t-y,c,w,e,6*c-1,6*w-1,5*c-1,5*w-1, b,b-a,b-x,b-y,d-1,d-t,d-x,d-y]
vars=(a,x,b,c,t,y,d,w,e)
polys=[s.Poly(q,*vars) for q in equations if q!=0]
def fmt(p):
    q=s.Poly(p,*vars)
    return '+'.join('('+str(co)+')' + ''.join('*'+str(v)+'^'+str(i) for v,i in zip(vars,mon) if i) for mon,co in q.terms()) or '0'
p=int(sys.argv[1]) if len(sys.argv)>1 else 0
assert p == 0 or (p > 13 and s.isprime(p))
print('ring R='+str(p)+',('+','.join(map(str,vars))+'),dp;')
print('option(redSB);')
print('ideal I='+','.join(fmt(q.as_expr()) for q in polys)+';')
print('ideal J=std(I); size(J); dim(J);')
print('LIB "elim.lib";')
print('poly guard='+ '*'.join('('+fmt(q)+')' for q in guards)+';')
print('ideal K=sat(J,ideal(guard))[1]; size(K); dim(K); K; quit;')
print('degrees terms',[(q.total_degree(),len(q.terms())) for q in polys],file=sys.stderr)
