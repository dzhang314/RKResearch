"""Exact affine gate of the chronological third active quartic receiver."""
from sympy import QQ, factor
from sympy.polys.fields import field

F,T,V=field('t v',QQ);o=F(1);z=F(0)
q,k,s=2*o/5,-o/5,3*o/2
t,x=T/q,(1-T)/q
pts=[z,o,o/2,q,s*q,k,o-k,T,o-T]
def mul(A,B):
    C=[z]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            C[i+j]+=a*b
    return C
def nd(L):
    P=[o]
    for y in L:
        P=mul(P,[-y,o])
    return P
def g(y):
    D=nd(x for x in pts if x!=y)
    return sum(c/(i+1)for i,c in enumerate(mul(D,[V,-o,o])))
r=(t**3/3-t*t/2)/(s*(s-1))
bs,bt=s*s/2,t*t/2-r*s
Gs,Gt=bs-s**4/4,bt+r*s**3-t**4/4
Hs,Ht=-bs/4,-bt/4
w=4*(1-s)*(1-t)
A=x*(x-t)/(s*(s-t))*(Gs+w*Hs)
B=x*(x-s)/(t*(t-s))*(Gt+w*Ht)
C=x**4/4-(s+t)*x**3/3+s*t*x*x/2
r3=A*g(s*q)+B*g(T)+C*g(1-T)
tt,vv=T.as_expr(),V.as_expr()
slope=-((tt-1)*(2*tt-1)*(5*tt-2)*(1844*tt-21))/2419200
constant=(tt-1)*(2*tt-1)*(5*tt-2)*(7574*tt-921)/53222400
assert factor(r3.as_expr()-slope*vv-constant)==0
ans=(7574*tt-921)/(22*(1844*tt-21))
assert factor(-constant/slope-ans)==0
assert factor(ans.subs(tt,QQ(1,15))+QQ(6241,33638))==0
print('Original quartic third-receiver gate, exact affine quadratic-pair solve with live rational coefficient')
