from fractions import Fraction as F
from itertools import combinations
from sys import argv
assert argv[1:] in ([],["direct"])
direct=argv[1:]==["direct"]
n=8
A=[[F((i+1)*(j+2)-3*i*j,2+i+j) if j<=i else F(0) for j in range(n)] for i in range(n)]
count=0
for p,q in combinations(range(n),2):
    reps=tuple(i for i in range(n) if i!=q)
    pr=lambda i:p if i==q else i
    c={i:[j for j in range(n) if pr(j)==i] for i in reps}
    for sign in (-1,1):
        v={i:F(sign*i*i+3*i-2,i+7) for i in reps}
        P=[v[pr(i)] for i in range(n)]
        AP=[sum(A[i][k]*P[k] for k in range(n)) for i in range(n)]
        if direct:
            B={i:{j:F(0) for j in reps} for i in reps}
            for i in reps:
                for j in range(i+1):
                    B[i][pr(j)]+=A[i][j]
        else:
            B={i:{j:sum(A[i][k] for k in c[j]) for j in reps} for i in reps}
        assert tuple(sum(B[i][j]*v[j] for j in reps) for i in reps)==tuple(AP[i] for i in reps)
        assert all(B[i][i]==A[i][i] for i in reps)
        assert all(B[i][j]==0 for i in reps for j in reps if j>i)
        # A raw prefix is zero if and only if its earliest representatives are.
        for h in range(n):
            assert all(P[j]==0 for j in range(h))==all(v[j]==0 for j in reps if j<h)
        count+=1
assert count==56
print("56 exact earliest-representative triangular decoder controls; no global high-grade pooling")
