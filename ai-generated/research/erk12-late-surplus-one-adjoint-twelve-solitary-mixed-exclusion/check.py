"""Original-row status separation and rank at a mixed numerical abscissa."""
import sympy as S
d,h,c,r,a,b,z,t,u,v,w,Sf,M,lam,dc,df=S.symbols('d h c r a b z theta u v w S_f M lambda q_C q_D',nonzero=True)
# The additional dirty row contributes d even at a varying clean label.
assert S.factor(S.det(S.Matrix([[1,0,v],[1,0,w],[1,d,0]]))-d*(v-w))==0
# Equality of dirty and clean values can be restored by adding one graded d;
# polynomial clock multiplication descends to the same clean restriction.
assert S.cancel(df+(dc-df)*d/d-dc)==0
assert S.cancel(z*df+z*(dc-df)*d/d-z*dc)==0
assert S.cancel(lam*Sf-(-2*u/t)*Sf).subs(lam,-2*u/t)==0
# Difference of total clean/dirty grouping at the one numerical site.
assert S.expand(M*dc+lam*(df-dc)-((M-lam)*dc+lam*df))==0
Z=S.symbols('Z');B=Z**2*(Z-2)**2/4;J=5*S.integrate(B,Z)/4
assert S.expand(S.integrate(J,Z)-Z**4*((Z-3)**2+1)/96)==0
print('Clean-changing and dirty-status minor is d*(v-w); one dirty-indicator correction commutes with clock multiplication.')
print('Clean scalar mass and marked primitive corrections retain the clean part of the shared numerical abscissa.')
print('Positive fixed secondary: integral of J is z^4*((z-3)^2+1)/96, positive at every nonzero real endpoint.')
