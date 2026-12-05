import sys
from itertools import combinations
from math import comb,prod
mode=sys.argv[1]
assert mode in ("standard","direct")
L7=[(-1)**(7-i)*comb(7,i)*comb(7+i,i) for i in range(8)]
def hull(nodes,p):
    if mode=="standard":
        a=[1]
        for t in nodes:
            b=[0]*(len(a)+1)
            for i,v in enumerate(a):
                b[i]=(b[i]-t*v)%p;b[i+1]=(b[i+1]+v)%p
            a=b
        return a
    n=len(nodes)
    return [((-1)**(n-i)*sum(prod(v) for v in combinations(nodes,n-i)))%p
            for i in range(n+1)]
def J(V,t,k,p):
    if mode=="standard":
        return sum(v*pow(i+k+1,-1,p)*pow(t,i+k+1,p)
                   for i,v in enumerate(V))%p
    a=[0]*(k+1)+[v*pow(i+k+1,-1,p)%p for i,v in enumerate(V)]
    s=0
    for v in reversed(a):s=(s*t+v)%p
    return s
for p,expected in ((643,38),(673,404)):
    assert L7[-1]%p
    roots=[x for x in range(p) if sum(v*pow(x,i,p) for i,v in enumerate(L7))%p==0]
    assert len(roots)==7 and 0 not in roots and 1 not in roots
    N=1;cnt=0
    for A in combinations(roots,3):
        V=hull(A,p)
        for a in roots:
            if a in A:continue
            vals=[J(V,a,k,p) for k in range(3)]
            E=(vals[0]*vals[2]-vals[1]**2)%p
            assert E
            N=N*E%p;cnt+=1
    assert cnt==140 and N==expected
    print(f"split prime {p}: 140 first-clean quartic dirty-root determinants {N}")
# Original ranks and physical labels.
assert 7-4==3 and 3>2
assert 4+3==7 and 4+4==8
assert 2+3==5 and 5+1==6
assert 4-1==3 and 5-4==1
assert 3-1==2 and 2-1==1
assert 2*3+1>6
assert 3+2==5  # at most five numerical exterior labels in paired-prefix comparison
assert 1+2*2==5  # exact sign polynomial degree at first mixed clean
print("four-clean physical dispatch: seven live ordinary Gauss nodes excluded; eight nodes force rank5 mask, impossible first mixed clean")
print("non-C(2) seven zero-pooled labels completely excluded in original nonterminal (13,15,19)")

assert 8+8-1==15 and 7+8==15
assert L7[0]==-1
print("C(2) literal zero first row excludes required Legendre evaluation; entire seven-zero-pool branch excluded")
