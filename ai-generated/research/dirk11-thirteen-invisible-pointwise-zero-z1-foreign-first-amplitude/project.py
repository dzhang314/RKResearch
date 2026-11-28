"""Exact determinant elimination for a genuine first pre-fourth ghost."""
import sympy as S
X,ell,mu,s2,s1,s0=S.symbols('X ell mu s2 s1 s0')
S_old=X**3+s2*X**2+s1*X+s0
lam=S.Rational(1,4)-ell
pclear=lam*(s1*mu-(S.Rational(1,2)-ell)*s0)
Q=mu**2*X**2+pclear*X+lam*s0*mu
F0=(S.Rational(1,3)-ell)*pclear+mu**3-lam*s2*mu**2
f0=S.Poly(F0,ell)
assert f0.degree()==3 and f0.LC()==s0
# 60 mu^2 times I^2P/X. The first two columns use true C(q)=0.
R=3*mu**2*X**4+5*pclear*X**3+10*lam*s0*mu*X**2
cols=[(ell*X-mu)*Q,X*(ell*X-mu)*Q,R]
cs=[S.Poly(S.rem(c,S_old,X),X) for c in cols]
N=S.Matrix([[c.nth(i) for c in cs] for i in range(3)])
F1=S.factor(N.det(method='domain-ge'))
record=S.Poly(S.resultant(F0,F1,ell),mu,s2,s1,s0,domain=S.QQ)
factors=record.factor_list()[1]
amp=(96*mu**3*s2**2*s1**2*s0-16*mu**3*s2*s1**4
     -1152*mu**3*s2*s1*s0**2+112*mu**3*s1**3*s0+3456*mu**3*s0**3
     -96*mu**2*s2**2*s1*s0**2+20*mu**2*s2*s1**3*s0
     +576*mu**2*s2*s0**3-80*mu**2*s1**2*s0**2
     +24*mu*s2**2*s0**3-8*mu*s2*s1**2*s0**2+12*mu*s1*s0**3+s2*s1*s0**3)
expected=[(s0,11),(mu,15),(amp,1)]
assert [(f.monic(),n) for f,n in factors]==[(S.Poly(q,mu,s2,s1,s0,domain=S.QQ).monic(),e) for q,e in expected]
A=S.Poly(amp,mu)
assert A.nth(0)==s2*s1*s0**3
assert A.nth(2).subs(s2,0)==-80*s1**2*s0**2
assert A.nth(2).subs(s1,0)==576*s2*s0**3
assert A.nth(3).subs({s2:0,s1:0})==3456*s0**3
print('Exact resultant: rational unit times s0^11 mu^15 times one degree-three amplitude polynomial.')
print('All s0-live specializations retain a nonzero amplitude equation and an exact cubic slope equation.')
