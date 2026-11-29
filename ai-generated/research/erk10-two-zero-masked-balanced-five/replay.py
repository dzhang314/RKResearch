"""Exact rational source of the balanced five-clock obstruction; requires SymPy."""
from pathlib import Path
import sympy as s

X, p, w, q = s.symbols("X p w q")
L = 42*X**4 - 84*X**3 + 56*X**2 - 14*X + 1
H = X*L
W = s.rem(X*(1-X)*s.diff(L,X), L, X)
def at(f,z): return f.subs(X,z)
def J(f): return s.integrate(f,X)
def avg(f): return s.integrate(f,(X,0,1))
def prim(f,*gens):
    poly = s.Poly(f,*gens).clear_denoms(convert=True)[1].primitive()[1]
    return (poly if poly.LC()>0 else -poly).as_expr()
def quot(f,g,*gens): return s.exquo(f,g,*gens)

assert all(avg(X*(1-X)*L*X**k)==0 for k in range(4))
j = avg(X*(1-X)*s.cancel((L-at(L,q))/(X-q)))
assert s.rem(q*(1-q)*at(s.diff(L,X),q)*j, at(L,q),q) == s.Rational(1,30)
assert s.gcd(L, at(L,2*X))==1 and at(L,2)*at(L,s.Rational(1,2))!=0
assert s.gcd(L,s.diff(L,X))==1 and at(L,0)*at(L,1)!=0

t = p/2
Lt,Lp,Wt,Wp = at(L,t),at(L,p),at(W,t),at(W,p)
delta = s.expand(Lt*Wp-Lp*Wt)
nd,nk = -t*Lt*Wp + p*Lp*Wt, (t-p)*Lt*Lp
C = prim(quot((delta*X+nd)*L+nk*W, p*(X-p)*(X-t), X,p), X,p)
assert s.degree(C,X)==3 and s.degree(C,p)==6
assert s.cancel(s.LC(s.Poly(C,X))*p/delta)==-24
F = X*(X-t)*(X-p)*(X-w)
A = prim(quot(at(J(F),p)*at(H,w)-at(J(F),w)*at(H,p), p*w*(p-w), w,p),p,w)
assert s.degree(A,w)==3
U=X**2*(X-p)**2
V=J(U)
Uq=(1-X)**2*(X-q)**2
D,N=avg(U*Uq),avg((X*U-V)*Uq)
c3,c2,c1,_=s.Poly(C,X).all_coeffs()
B=prim(c3*(N*N+N*D*q+D*D*q*q)+c2*(N*D+D*D*q)+c1*D*D,p,q)
R=prim(s.resultant(at(C,w),A,w),p)
S=prim(s.resultant(at(C,q),B,q),p)
assert (s.degree(R,p),s.degree(S,p))==(33,66)
assert s.gcd(R,S)==1
assert [(s.degree(f,p),n) for f,n in s.factor_list(R)[1]]==[(4,3),(21,1)]
assert [(s.degree(f,p),n) for f,n in s.factor_list(S)[1]]==[(6,3),(48,1)]
assert s.rem(R,at(L,p)**3, p)==0
assert s.rem(S,prim(quot(delta,p,p),p)**3,p)==0
print("exact rational eliminants: degrees 33,66; gcd 1")
print("source L and scalar Jacobi remainder, C cubic, cleared contrasts, factor ledger: passed")

# Portable kernel receipt data; degrees are retained on both sides of this reduction.
R101,S101=(s.Poly(f,p,modulus=101) for f in (R,S))
E,G,one=s.gcdex(R101,S101)
assert [R101.degree(),S101.degree()]==[33,66] and one.is_one
def coeffs(poly): return [int(a)%101 for a in reversed(poly.all_coeffs())]
tables={k:coeffs(v) for k,v in [('r',R101),('s',S101),('e',E),('g',G)]}
lean=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/ERK10TwoZeroMaskedFiveExit.lean'
if __name__=='__main__':
    for k,v in tables.items(): assert f'def {k} : List Nat := {v}' in lean.read_text()
    print("all four coefficient tables agree with portable F_101 Bezout receipt")
