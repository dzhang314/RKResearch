"""Exact degree and true signed residue identities for the live feeder."""
import sympy as S
X,r0,r1,r2,r3,a,b,s,la,lb,ls=S.symbols("X r0 r1 r2 r3 a b s la lb ls")
K=X*S.prod(X-q for q in (r0,r1,r2,r3))
p,rem=S.div(X**7,K,X)
assert S.degree(rem,X)<=4 and S.Poly(p,X).nth(2)==1
assert S.degree(S.integrate(X**7,X),X)==8
def B(t):return ((),)*(t-1)
def sz(t):return 1+sum(map(sz,t))
u=B(8);v=(u,);w=(v,)
assert list(map(sz,(u,v,w,(w,()),w+((),()))))==[8,9,10,12,12]
Bba=la*(1-a)**2/(2*lb*(1-b))
Bsb=lb*(1-b)**2/(2*ls*(1-s))
res=-ls*(1-s)**2*Bsb/2
assert S.cancel(res+lb*(1-s)*(1-b)**2/4)==0
n=10
w0=(1-X)*X**n/n
w1=(1-X)**2*X**(n-1)/2
assert S.integrate(w0-w1,(X,0,1))==0
print("literal grades 8/9/10/12, monic higher quadratic source, signed sole-feed residue")
