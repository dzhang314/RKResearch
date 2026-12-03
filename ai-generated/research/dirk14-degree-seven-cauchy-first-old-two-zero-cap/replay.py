from itertools import permutations
from math import prod
import sympy as S

T,r,alpha,u=S.symbols("T r alpha u")
q0=T*(T-1)*(5*T*T-5*T+1)
q1=T*(T-1)*(14*T**3-21*T*T+9*T-1)
L=-120*T*(T-1)*(T-S.Rational(1,2))
V=T**6-T-S.Rational(15,7)*T*(T-1)
PP=[q0,q1,L,V]
J=lambda p:S.Poly(p,T).integrate().as_expr()
def F(p):
    h=S.Poly(p-p.subs(T,r),T).exquo(S.Poly(T-r,T)).integrate().eval(1)
    return S.expand(alpha*p.subs(T,r)-h)
def eq(a,b):assert S.cancel(a-b)==0
def det3(M):
    return sum((-1)**sum(k[i]>k[j]for i in range(3)for j in range(i+1,3))*
              prod(M[i][k[i]]for i in range(3))for k in permutations(range(3)))
fs,gs=list(map(F,PP)),[F(J(p))for p in PP]
pilot=S.expand(gs[0]*fs[1]-gs[1]*fs[0])
E=[p.subs(T,u)for p in PP]
Ju=[J(p).subs(T,u)for p in PP]
def minor(i):
    m=det3([[fs[k],E[k],Ju[k]]for k in (0,1,i)])
    return S.Poly(m,u).exquo(S.Poly(u**4*(u-1)**4,u)).as_expr()
mL,mV=minor(2),minor(3)
f1,f0=S.Poly(mL,alpha).all_coeffs()
g1,g0=S.Poly(mV,alpha).all_coeffs()
q2,q1,q0=S.Poly(pilot,alpha).all_coeffs()
H=q2*f0*f0-q1*f0*f1+q0*f1*f1
D=7*u*u-7*u+2
A=5*u*u-4*u+1
B=5*u*u-6*u+2
C=5*u*u-5*u+1
eq(f1*g0-f0*g1,-r*(r-1)*(r-u)*D*(r*D-u*A)/9)
eq(H.subs(r,u),49*u**4*(u-1)**4*D/27)
eq(H.subs(r,u*A/D),49*u**4*(u-1)**4*A*A*B*B*C*C/(27*D**5))
print("Original normalized print minors yield the exact guarded pole relation; the same-clock case is incompatible.")
print("Undivided original-pilot homogenization reduces to a square with only the quadratic exceptional factor.")

def rem(P):
    return S.Poly(S.expand(P.subs(r,(5*u-1)/3)),u).rem(S.Poly(C,u)).as_expr()
eq(rem(mL),0)
eq(rem(mV),-(alpha+78*u-39)/127575)
eq(S.rem(S.expand(rem(pilot).subs(alpha,39-78*u)),C,u),S.Rational(9,400))
eq(S.rem(D,C,u),S.Rational(3,5))
eq(S.rem(u*A-(5*u-1)*D/3,C,u),0)
print("Both exceptional real embeddings pay the dropped leading coefficient but fail the exact original pilot 9/400.")
