"""Exact rational audit of both actual moving early controls (no scalar claims)."""
from math import prod
from sympy.polys.fields import field
from sympy.polys.rings import ring
from sympy import QQ
K,r,u=field("r,u",QQ)
T,X=ring("x",K)
o,i=K.zero,K.one
def H(ts):return prod((X-t for t in ts),start=T.one)
def e(p,x):return sum((v*(x**k if k else i) for (k,),v in p.items()),o)
def J(p):return T.from_dict({(k+1,):v/(k+1)for (k,),v in p.items()})
def fit(ts,vs):return sum((a*H(ts[:j]+ts[j+1:])/prod((t-z for z in ts[:j]+ts[j+1:]),start=i)
    for j,(t,a) in enumerate(zip(ts,vs))),T.zero)
def row(ts,tar):
    return [sum((q*H(ts[:j]+ts[j+1:]).get((k,),o) for k,q in enumerate(tar)),o)/
        prod((t-z for z in ts[:j]+ts[j+1:]),start=i) for j,t in enumerate(ts)]
la=3*(r-1)*(r-2)
d=r*r-4*r*u+u*u
z=-r*u*(r+u)/d
hr=r**3/(36*(r-1))
hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
hz=-r**3*u**3*(r+u)**2*(2*r-u)*(5*r*r-14*r*u+5*u*u)/(36*(r-1)*d**4)
G=[o,i/6,o,o,o]
h=[o,o,hr,hu,hz]
Y=[o,i,r,u,z]
assert len(set(Y))==5 and all(h[2:])
A=[[o],[i/2,i/2]]
A+=[row(Y[:3],[r,r*r/2,r**3/3]),
    row(Y[:4],[u,u*u/2,u**3/3,u**4/4+la*hu])]
dp=lambda a,b:sum((x*y for x,y in zip(a,b)),o)
pw=lambda t:[q**t if t else i for q in Y]
P=fit([r,u],[(dp(A[j],pw(4))-Y[j]**5/5)/h[j]for j in (2,3)])
Q=fit([r,u],[dp(A[j],h)/h[j]for j in (2,3)])
A+=[row(Y,[z,z*z/2,z**3/3,z**4/4+la*hz,z**5/5+e(P,z)*hz])]
for k,(x,g,j,a) in enumerate(zip(Y,G,h,A)):
    assert len(a)==k+1
    E=[x,x*x/2,x**3/3+g,x**4/4+3*g/2+la*j,x**5/5+9*g/5+e(P,x)*j]
    assert [dp(a,pw(n))for n in range(5)]==E
    assert dp(a,G)==g/2+j and dp(a,h)==e(Q,x)*j
print("All 35 original moving first-five scalar and marked reads are exact over Q(r,u).")
