from sympy import symbols, integrate, cancel, Rational
u=symbols('u')
D=132*u**5-330*u**4+300*u**3-120*u*u+20*u-1
phi=integrate(u*D,u)
assert integrate(-(1-u)*D,(u,0,1))==Rational(1,42)
assert integrate(u*D,(u,0,1))==Rational(1,42)
m=Rational(1,2)
L=cancel(u*(1-u)*D/((u-m)*m*(1-m)*D.diff(u).subs(u,m)))
assert L.subs(u,m)==1
ww=integrate(L,(u,0,1))
assert ww==Rational(128,525)
assert D.diff(u).subs(u,m)==Rational(5,4) and phi.subs(u,m)==-Rational(5,1344)
assert (ww*D.diff(u)*(u-1)*phi).subs(u,m)==Rational(1,1764)
a,c,S,q,P,k,eta,T,lam,ref=symbols('a c S q P k eta T lam ref')
det=a*a*q*P-S*a*c-c*c
db=-k*(c+S*a)/(eta*P*T)
hh=k*a/T
assert cancel(c*db+a*q*hh/eta-k*det/(eta*P*T))==0
D2=symbols('D2',nonzero=True)
assert cancel(-(-4/(3*D2))/(1764*lam)-1/(1323*D2*lam))==0
M0,M1,v,w=symbols('M0 M1 v w')
h0=(M1-w*M0)/(v-w);h1=M0-h0
assert cancel(h0+h1-M0)==0 and cancel(v*h0+w*h1-M1)==0
assert cancel(h0.subs(M0,0)+h1.subs(M0,0))==0
print('fixed endpoint weights, midpoint weight and signed residue constant 1/1764 verified exactly')
print('ordinary Cauchy normalization k/eta=1/(1323 D5(2t) lambda_T), including an occupied midpoint')
print('two-head signed residue recovery is invertible even with zero pooled h; no tableau existence claim')
