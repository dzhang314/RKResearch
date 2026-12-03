"""Exact normalized three-site weighted moment and third-clock obstruction."""
from fractions import Fraction as F
from sys import argv
assert argv[1:] in ([],["direct"])
P=[F(-4,35),F(6,7),F(-12,7),F(1)]
moment=lambda coeff,k:sum((v/F(i+k+1) for i,v in enumerate(coeff)),F(0))
ev=lambda f,x:sum((c*x**i for i,c in enumerate(f)),F(0))
def mul(a,b):
    x=[F(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):x[i+j]+=u*v
    return x
def minor(v,j):return [row[:j]+row[j+1:] for row in v[1:]]
def det(M):
    return sum(((-1)**j*x*det(minor(M,j)) for j,x in enumerate(M[0])), F(0)) if M else F(1)
def add(a,b):
    return [(a[i] if i<len(a) else F(0))+(b[i] if i<len(b) else F(0)) for i in range(max(len(a),len(b)))]
M=[[F(1,j+i+2) for i in range(3)] for j in range(3)]
d=det(M)
assert d==F(1,43200)
if argv[1:]:
    rhs=[-F(1,i+5) for i in range(3)]
    v=[det([[rhs[i] if j==k else M[i][j] for j in range(3)] for i in range(3)])/d for k in range(3)]
    assert v+[F(1)]==P
else:
    assert [moment(P,k) for k in (1,2,3)]==[0,0,0]
    # Independent Schur determinants of the monomial Gram with weight x.
    assert det([row[:2] for row in M[:2]])==F(1,72)
S=[F(12,7),F(-1)]
U=add([F(6,7)],[-x for x in mul([0,1],S)])
E=add(mul([0,1],add(mul(S,S),[-6*x for x in U])),mul(U,S))
rr=[F(192,245),F(-6,7)]
if argv[1:]:
    # Verify the degree-three identity by four distinct rational evaluations, not division.
    for t in (F(-2),F(0),F(3,5),F(11,8)):
        s=F(12,7)-t; u=F(6,7)-t*s
        assert t*(s*s-6*u)+u*s == -6*ev(P,t)+ev(rr,t)
else:
    v=[E[i]-E[-1]*P[i] for i in range(4)]
    assert v==rr+[0,0]
t=-rr[0]/rr[1]
assert t==F(32,35) and 35*ev(P,t)==F(4,175)
print("Exact normalized weighted cubic Gram",d)
print("Charged-third residual root",t,"fails the cubic by",35*ev(P,t))
