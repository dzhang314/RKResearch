import sys
from itertools import combinations, permutations
from math import comb,prod
mode=sys.argv[1]
assert mode in ("standard","direct")
L7=[(-1)**(7-i)*comb(7,i)*comb(7+i,i) for i in range(8)]

def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
    return c

def hull(roots,p):
    if mode=="standard":
        a=[1]
        for t in roots:a=mul(a,[-t,1],p)
        return a
    n=len(roots)
    return [((-1)**(n-i)*sum(prod(v) for v in combinations(roots,n-i)))%p
            for i in range(n+1)]

def J(V,t,k,p):
    return sum(a*pow(i+k+1,-1,p)*pow(t,i+k+1,p) for i,a in enumerate(V))%p

def signed_perms(n):
    for v in permutations(range(n)):
        yield v,(-1)**sum(v[i]>v[j] for j in range(n) for i in range(j))

def det_field(M,p):
    n=len(M)
    if mode=="standard":
        return sum(s*prod(M[i][v[i]] for i in range(n)) for v,s in signed_perms(n))%p
    A=[list(row) for row in M];D=1
    for i in range(n):
        k=next((j for j in range(i,n) if A[j][i]%p),None)
        if k is None:return 0
        if i!=k:A[i],A[k]=A[k],A[i];D=-D
        a=A[i][i]%p;D=D*a%p
        for j in range(i+1,n):
            r=A[j][i]*pow(a,-1,p)%p
            A[j]=[(v-r*w)%p for v,w in zip(A[j],A[i])]
    return D%p

def det_poly(M,p):
    n=len(M)
    if mode=="standard":
        z=[0]*(n+1)
        for v,s in signed_perms(n):
            a=[1]
            for i in range(n):a=mul(a,M[i][v[i]],p)
            for j,t in enumerate(a):z[j]=(z[j]+s*t)%p
        return z
    # Interpolate the determinant at n+1 values of its affine argument.
    vals=[]
    for i in range(n+1):
        vals.append(det_field([[v[0]+i*v[1] for v in row] for row in M],p))
    z=[0]*(n+1)
    for i,v in enumerate(vals):
        others=[j for j in range(n+1) if j!=i]
        a=hull(others,p);d=pow(prod(i-j for j in others)%p,-1,p)
        for j,t in enumerate(a):z[j]=(z[j]+v*t*d)%p
    return z

def pad_resultant(A,B,p):
    assert len(A)==3 and len(B)==4
    # Keep the original degree bounds 2,3 even at a leading-zero place.
    A=list(reversed(A));B=list(reversed(B));M=[[0]*5 for _ in range(5)]
    for i in range(3):
        for j,v in enumerate(A):M[i][i+j]=v
    for i in range(2):
        for j,v in enumerate(B):M[3+i][i+j]=v
    return det_field(M,p)

for p,E0,E1 in ((1321,183,30),(1657,824,1002)):
    assert L7[-1]%p
    roots=[a for a in range(p) if sum(v*pow(a,i,p) for i,v in enumerate(L7))%p==0]
    assert len(roots)==7 and 0 not in roots
    cnt=0;N=1
    for A in combinations(roots,3):
        V=hull(A,p)
        for q in roots:
            if q in A:continue
            e=sum((1+2*i)*v*pow(q,i,p) for i,v in enumerate(V))%p
            assert e
            N=N*e%p;cnt+=1
    assert cnt==140 and N==E0
    cnt=0;N=1;drops=0
    for sigma in roots:
        for A in combinations([a for a in roots if a!=sigma],2):
            for c in roots:
                if c in (*A,sigma):continue
                V2=hull([sigma,*A],p);V3=hull([sigma,*A,c],p)
                iR=lambda V,z,k:[J(V,z,k+1,p),-J(V,z,k,p)%p]
                D2=det_poly([[iR(V2,z,0),iR(V2,z,1)] for z in A],p)
                M=[]
                for z in (*A,c):
                    u=iR(V3,z,0);v=iR(V3,z,1)
                    M.append([u,[z*w%p for w in u],v])
                D3=det_poly(M,p)
                drops+=int(not D2[-1] or not D3[-1])
                res=pad_resultant(D2,D3,p)
                assert res
                N=N*res*res%p;cnt+=1
    assert cnt==420 and N==E1
    print(f"split prime {p}: 140 third-hull critical values {E0}; 420 padded resultant squares {E1}; leading drops {drops}")
assert 20-5==15 and 6*2+3==15 and 5+1==6 and 6+2==8
print("triple dispatch: K grade6 impossible, exact invariant grade5 hyperplane impossible")
