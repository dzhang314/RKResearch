"""Independent rational consistency checks for the real moment-rank proof."""
from sys import argv
from fractions import Fraction as Q
from math import prod
from itertools import combinations
direct=argv[1:]==['direct']
assert direct or argv[1:]==['fast']

# Read the top interpolating coefficient of a vector of five scalar values.
ss=tuple(map(Q,(-2,-1,Q(1,2),3,4)))
def mom(s,vals):
    if direct:
        V=vals[:]
        for i in range(1,len(s)):
            V=[(V[j+1]-V[j])/(s[j+i]-s[j]) for j in range(len(V)-1)]
        return V[0]
    return sum(v/prod(s0-t for t in s if t!=s0) for s0,v in zip(s,vals))
m=[mom(ss,[s**n for s in ss]) for n in range(7)]
e1=sum(ss); e2=sum(a*b for a,b in combinations(ss,2))
assert m==[0,0,0,0,1,e1,e1**2-e2]
assert sum(t*t for t in ss)==e1*e1-2*e2
assert len(ss)*sum(t*t for t in ss)-e1*e1==sum((a-b)**2 for a,b in combinations(ss,2))
print("The fifth initial-zero alternative gives the real Cauchy obstruction by the two top interpolants.")

for j0 in range(4):
    for missing in range(-1,6):
        if direct:
            ds=[]
            for n in range(6):
                live=(n+1>=j0 and (n<j0 or n!=missing))
                ds.append(live)
        else:
            live=set(range(max(0,j0-1),6))
            if missing>=j0:live.discard(missing)
            ds=[k in live for k in range(6)]
        assert sum(ds[1:])>=3
        assert sum(ds[j] or ds[j+1] for j in range(5))>=4
for j in range(2,6):
    m=[Q(0)]*7
    m[j]=Q(3,8)
    z=Q(-7,19)
    ds=[m[k+1]-z*m[k] for k in range(6)]
    assert sum(d!=0 for d in ds[1:])==2 and ds[j-1] and ds[j]
    assert -ds[j]/ds[j-1]==z
print("The two-zero-or-more difference patterns and active edge counts separate the exceptional and regular banks.")

def rank(A):
    M=[list(map(Q,row)) for row in A]
    if direct:M=[list(r) for r in zip(*M)]
    r=0
    for j in range(len(M[0])):
        ix=next((i for i in range(r,len(M)) if M[i][j]),None)
        if ix is None:continue
        M[r],M[ix]=M[ix],M[r]
        u=M[r][j]
        for i in range(r+1,len(M)):
            t=M[i][j]
            if t:M[i]=[a*u-b*t for a,b in zip(M[i],M[r])]
        r+=1
        if r==len(M):break
    return r
for a,b,z in ((Q(-1,9),Q(1,9),Q(1)),(Q(-5,6),Q(1,9),Q(3,4)),
              (Q(-4,9),Q(0),Q(2,3)),(Q(1,8),Q(-1,13),Q(2))):
    nu=a+b*z; xi=nu/z
    m=[Q(1)]
    for n in range(6):
        # Pick an unsingular normalized synthetic recursion; exceptional
        # initial zeros are covered by the separate support check.
        den=Q(1,n+2)-b
        assert den
        m.append(a*m[-1]/den)
    d=[m[i+1]-z*m[i] for i in range(6)]
    assert all((1-xi*k)*(1-b*(k+1))*d[k-1]==k*a*(1-xi*(k+1))*d[k-2] for k in range(2,7))
    M=[(d[k-1],k*d[k-1],k*k*d[k-1],-k*d[k-2],-k*k*d[k-2]) for k in range(2,7)]
    assert rank(M)==(4 if nu else 3)
    r0,r1=a*(1-xi), -a*xi
    if xi:
        assert -r1/(r0-r1)==xi
        quotient=(1-b)+b  # quotient evaluated at k=-1, even if xi=-1
        assert quotient==1 and (r0-r1)/(xi-b)==z
    else:
        assert r0==a and -a/b==z
print("Exact synthetic controls reproduce the regular rank-4 and zero-diagonal rank-3 systems and the divided normalization.")
