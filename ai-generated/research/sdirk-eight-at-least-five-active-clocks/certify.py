"""Over the original integers, eliminate the second Gaussian label for all three true reverse-head obstructions."""
from flint import fmpz_mpoly_ctx as MC,fmpz_poly as Z,fmpq_poly as Q
from math import comb
R=MC.get(('g','x'));g,x=R.gens();f=lambda y:1-20*y+90*y**2-140*y**3+70*y**4
D=(f(x)-f(g))//(x-g);assert D*(x-g)==f(x)-f(g)
Y=Z([0,1]);F=f(Y)
assert F.factor()[1]==[(F,1)] and all(k%5==0 for k in [20,90,140,70]) and 70%25!=0 # reciprocal is Eisenstein
for name,H in [('double',f(4*g-x)),('progression',f(2*x-g)),('silent',-(x-g)**3+4*g*(x-g)**2+g*g*(x-g)-2*g**3)]:
 d=D.resultant(H,1).to_dict();assert all(j==0 for i,j in d);T=Z([d.get((k,0),0) for k in range(1+max(i for i,j in d))]);G,A,B=Q(T).xgcd(Q(F));assert G==1 and A*Q(T)+B*Q(F)==1
 print(name,'true x-degrees',max(j for i,j in D.to_dict()),max(j for i,j in H.to_dict()),'original resultant g-degree',T.degree(),'rational Gaussian gcd 1')
u=Y;k=4*u-(1+2*u-u**2)*(2-u);assert k==-u**3+4*u**2+u-2 and all(k(i) for i in [-2,-1,1,2])
C=MC.get(('s','b'));s,b=C.gens();q=s*s-2*s-1
assert ((4+b)*s-4*b)*q-4*s*(b-1-2*s+s*s)==b*(s**3-6*s*s+3*s+4)
print('original signed silent numerator, irreducible cubic and cleared true forward clean-shift identity')
