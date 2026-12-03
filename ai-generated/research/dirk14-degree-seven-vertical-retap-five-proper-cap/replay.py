#!/usr/bin/env python3
"""Exact signed-group scalar retap algebra; no rooted transport assumed."""
from sympy import Matrix, Poly, Rational as Q, factor, integrate, symbols, zeros

def compare(clocks,w):
    n=len(w)
    M=Matrix(n,n,lambda i,j: Q((i+2)*(j+1)+i-j,13+i+j) if j<=i else Q(0))
    groups={x:[i for i,y in enumerate(clocks)if x==y]for x in clocks}
    mass={x:sum(w[i]for i in v)for x,v in groups.items()}
    keep=sorted([x for x in groups if x and mass[x]],key=lambda y:groups[y][-1])
    assert len(keep)>=2
    reps={x:v[-1]for x,v in groups.items()}
    C=Matrix([[int(clocks[i]==x)for i in range(n)]for x in keep])
    V={}
    for x,J in groups.items():
        v=Matrix([a if clocks[i]==x else Q(0)for i,a in enumerate(w)])
        v[reps[x]]-=mass[x]
        assert sum(v)==0
        V[x]=v
    row=Matrix([[mass[x]*sum(M[i,reps[x]] for i in groups[y])/mass[y]
                 for x in [0]+keep]for y in keep])
    assert all(row[i,j]==0 for i in range(len(keep))for j in range(i+2,len(keep)+1))
    for j in range(5):
        f={x:Q(x)**j for x in clocks}
        wp=Matrix([w[i]*f[x] for i,x in enumerate(clocks)])
        before=C*M*wp
        sep=row*Matrix([f[x]for x in [0]+keep])
        rem=C*M*sum((f[x]*v for x,v in V.items()),start=zeros(n,1))
        assert before==Matrix([mass[x]*t for x,t in zip(keep,sep)])+rem
    for x in groups:
        s=Q(keep[0])
        assert (1-Q(x)/s)+Q(x)/s==1
        assert (Q(x)/s)*s==x

p=[0,2,3,1,2,5,3,4]
for a,b in [(-2,-3),(-2,7),(5,7)]:
    compare(p,[0,2,3,5,a,-7,b,11])
compare([0,2,1,2,3,4,5,2],[13,2,5,7,-11,17,19,-9])
print("Literal latest-representative scalar splitting checked for both pair pools and a triple.")

x,r,h=symbols("x r h")
P=Poly(x*(x-1)*(x-r),x)
K=lambda v: v.nth(2)+Q(3,2)*v.nth(3)+Q(9,5)*v.nth(4)
res=lambda p: integrate(p.as_expr(),(x,0,r))+h*K(p)
F=factor(res(P))
assert factor(F-r**3*(2-r)/12+(2*r-1)*h/2)==0
assert F.subs(r,Q(1,2))==Q(1,64)
F4=factor(res(Poly(x*P.as_expr(),x)).subs(h,r**3*(2-r)/(6*(2*r-1))))
assert factor(F4+r**3*(r-1)**3/(10*(2*r-1)))==0
print("The original normalized second scalar row fails at the cubic polar and everywhere else by its quartic read.")
