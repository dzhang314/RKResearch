from fractions import Fraction as Q
import sys

x=[Q(-2),Q(1,3),Q(3,2),Q(4)]
def derivative(i):
    d=Q(1)
    for j,z in enumerate(x):
        if j!=i:d*=x[i]-z
    return d
d=[1/derivative(i) for i in range(4)]
assert all(sum(w*z**k for w,z in zip(d,x))==0 for k in range(3))
X=[]
for F,G,L,B,special in [(Q(5),Q(2),Q(-4),Q(3),{}),
                       (Q(-8),Q(2),Q(-12),Q(3),{3:Q(5)}),
                       (Q(-3),Q(2),Q(-9,2),Q(3),{2:Q(7)}),
                       (Q(5),Q(0),Q(-4),Q(3),{})]:
    n=[L+B*z for z in x];k=[F+G*z for z in x]
    ordinary=[special[i] if not k[i] else d[i]*n[i]/k[i] for i in range(4)]
    assert all(b*a==e*f for b,a,e,f in zip(ordinary,k,d,n))
    assert sum(b*z*z for b,z in zip(ordinary,x))!=0
    if sys.argv[1]=='direct':
        adj=[b-ordinary[-1]*e/d[-1] for b,e in zip(ordinary[:-1],d[:-1])]
    else:
        c=ordinary[-1]/d[-1]
        adj=[b-c*e for b,e in zip(ordinary[:-1],d[:-1])]
    X.append(sum(a!=0 for a in adj))
assert X==[3,3,1,3]
print('Actual shared four-amplitude split: ordinary no-root, removed root, retained root, zero slope. Both leaf exclusions pinned.')
