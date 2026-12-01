"""156 rational support enclosures for the exact six-site Lobatto rule."""
from fractions import Fraction as F
from itertools import combinations
LOW=(64129925745,204149909283,395350391048,604649608951,795850090716,935870074254)
DEN=10**12
lo=lambda j:F(LOW[j],DEN)
hi=lambda j:F(LOW[j]+1,DEN)
q=lambda U:429*U**6-495*U**4+135*U**2-5
I=lambda p:sum((c/F(i+1)for i,c in enumerate(p)if not i%2),F(0))
Q=[F(-5),F(0),F(135),F(0),F(-495),F(0),F(429)]
B=[F(1),F(0),F(-1)]
def convolve(p,r):
    v=[F(0)]*(len(p)+len(r)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(r):v[i+j]+=a*b
    return v
assert all(I([F(0)]*j+convolve(B,Q))==0 for j in range(6))
assert all(0<lo(j)<hi(j)<1 and q(2*lo(j)-1)*q(2*hi(j)-1)<0 for j in range(6))
assert all(hi(j)<lo(j+1)for j in range(5))
print("Six exact Lobatto moment equations and six disjoint rational reverse-clock isolators.")

zero=(F(0),F(0));one=(F(1),F(1))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def mul(a,b):
    u=[x*y for x in a for y in b]
    return min(u),max(u)
def coeff(p,i):return p[i]if 0<=i<len(p)else zero
boxes=[(lo(i),hi(i))for i in range(6)]
def P(i,S):
    poly=[one]
    for j in (i,*S):
        A=boxes[j]
        poly=[add(coeff(poly,k-1),neg(mul(A,coeff(poly,k))))for k in range(len(poly)+1)]
    return poly
def ev(p,t):
    a=zero
    for c in p[::-1]:a=add(c,mul(t,a))
    return a
def J(i,S):
    p=[zero]+[(a/(j+1),b/(j+1))for j,(a,b) in enumerate(P(i,S))]
    return ev(p,boxes[i])
bound=F(4,10**6)
cnt=[[0,0]for _ in range(4)]
for i in range(6):
    for k in range(4):
        for S in combinations([j for j in range(6)if j!=i],k):
            l,h=J(i,S)
            assert h< -bound or l>bound
            cnt[k][int(l>bound)]+=1
assert cnt==[[6,0],[7,23],[46,14],[16,44]]
print("All 156 original support cases (6,30,60,60) strictly separated from zero by 4/10^6.")
print("Exact negative/positive counts by support size:",cnt)
