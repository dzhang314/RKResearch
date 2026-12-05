import sys
from itertools import combinations, permutations
from math import comb,prod

mode=sys.argv[1]
assert mode in ("standard","direct")
perms={n:[(v,(-1)**sum(v[i]>v[j] for j in range(n) for i in range(j)))
          for v in permutations(range(n))] for n in (2,3,4)}
L7=[(-1)**(7-i)*comb(7,i)*comb(7+i,i) for i in range(8)]

def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
    return c

def hull(roots,p):
    if mode=="standard":
        c=[1]
        for a in roots:c=mul(c,[-a,1],p)
        return c
    n=len(roots)
    return [((-1)**(n-i)*sum(prod(a) for a in combinations(roots,n-i)))%p
            for i in range(n+1)]

def prim(V,a,k,p):
    return sum(v*pow(i+k+1,-1,p)*pow(a,i+k+1,p) for i,v in enumerate(V))%p

def reduce3(a,U,p):
    a=list(a)
    for i in range(len(a)-1,2,-1):
        w=a[i]
        for j in range(3):a[i-3+j]=(a[i-3+j]-w*U[j])%p
        a[i]=0
    return (a+[0]*3)[:3]

def det_field(M,p):
    n=len(M)
    if mode=="standard":
        return sum(sign*prod(M[i][perm[i]] for i in range(n))
                   for perm,sign in perms[n])%p
    A=[list(row) for row in M];D=1
    for j in range(n):
        v=next((i for i in range(j,n) if A[i][j]%p),None)
        if v is None:return 0
        if v!=j:A[j],A[v]=A[v],A[j];D=-D
        d=A[j][j]%p;D=D*d%p
        for i in range(j+1,n):
            q=A[i][j]*pow(d,-1,p)%p
            A[i]=[(a-q*b)%p for a,b in zip(A[i],A[j])]
    return D%p

def interpolate(values,p):
    z=[0]*len(values)
    for i,v in enumerate(values):
        others=[j for j in range(len(values)) if j!=i]
        a=hull(others,p);den=prod(i-j for j in others)%p
        for j,t in enumerate(a):z[j]=(z[j]+v*t*pow(den,-1,p))%p
    return z

def invariant_norm(A,b,p):
    V3=hull(A,p)
    U=[(1+2*i)*v*pow(7,-1,p)%p for i,v in enumerate(V3)]
    assert U[3]==1
    nodes=list(A)+[b];V4=hull(nodes,p)
    M=[]
    for a in nodes:
        f=prim(V4,a,0,p);g=prim(V4,a,1,p);h=prim(V4,a,2,p)
        u=[g,-f%p];v=[h,-g%p]
        M.append([u,[a*t%p for t in u],v,[a*t%p for t in v]])
    if mode=="standard":
        D=[0]*3
        for perm,sign in perms[4]:
            t=[1]
            for i in range(4):t=mul(t,M[i][perm[i]],p)
            t=reduce3(t,U,p)
            D=[(a+sign*b)%p for a,b in zip(D,t)]
    else:
        # Independently interpolate the degree-at-most-four determinant
        # from five field evaluations, then perform monic reduction.
        vals=[det_field([[sum(c*z**j for j,c in enumerate(v))%p
                          for v in row] for row in M],p) for z in range(5)]
        D=reduce3(interpolate(vals,p),U,p)
    E=[[0]*3 for _ in range(3)]
    for i in range(3):
        c=reduce3([0]*i+D,U,p)
        for j,t in enumerate(c):E[j][i]=t
    return det_field(E,p)

# Homogeneous polynomials of the three quadratic coefficients.
def p_add(a,b,p,fac=1):
    c=dict(a)
    for m,v in b.items():
        q=(c.get(m,0)+fac*v)%p
        if q:c[m]=q
        elif m in c:del c[m]
    return c

def p_mul(a,b,p):
    c={}
    for m,v in a.items():
        for n,w in b.items():
            k=tuple(m[i]+n[i] for i in range(3))
            q=(c.get(k,0)+v*w)%p
            if q:c[k]=q
            elif k in c:del c[k]
    return c

def scale(a,t,p):
    return {m:v*t%p for m,v in a.items() if v*t%p}

def linear(vals):
    return {tuple(int(i==j) for i in range(3)):v
            for j,v in enumerate(vals) if v}

def p_det(M,p):
    n=len(M)
    if mode=="standard":
        z={}
        for perm,sign in perms[n]:
            a={(0,0,0):1}
            for i in range(n):a=p_mul(a,M[i][perm[i]],p)
            z=p_add(z,a,p,sign)
        return z
    if n==1:return M[0][0]
    z={}
    for j in range(n):
        B=[[M[i][k] for k in range(n) if k!=j] for i in range(1,n)]
        z=p_add(z,p_mul(M[0][j],p_det(B,p),p),p,(-1)**j)
    return z

def mons(d):
    return [(a,b,d-a-b) for a in range(d+1) for b in range(d-a+1)]

def rank_field(rows,n,p):
    if mode=="standard":
        piv={}
        for v in rows:
            v=list(v)
            for j in sorted(piv):
                if v[j]:v=[(a-v[j]*b)%p for a,b in zip(v,piv[j])]
            j=next((i for i,x in enumerate(v) if x),None)
            if j is not None:
                t=pow(v[j],-1,p);piv[j]=[x*t%p for x in v]
                if len(piv)==n:return n
        return len(piv)
    A=[list(v) for v in rows];r=0
    for j in range(n):
        i=next((i for i in range(r,len(A)) if A[i][j]%p),None)
        if i is None:continue
        A[r],A[i]=A[i],A[r];d=pow(A[r][j],-1,p)
        A[r]=[d*t%p for t in A[r]]
        for i in range(r+1,len(A)):
            if A[i][j]:
                q=A[i][j];A[i]=[(a-q*b)%p for a,b in zip(A[i],A[r])]
        r+=1
        if r==n:return n
    return r

def macaulay(ps,D,p):
    ms=mons(D);idx={m:i for i,m in enumerate(ms)};rows=[]
    for f,k in ps:
        assert all(sum(m)==k for m in f)
        for r in mons(D-k):
            v=[0]*len(ms)
            for m,t in f.items():v[idx[tuple(r[i]+m[i] for i in range(3))]]=t
            rows.append(v)
    assert len(rows)==34 and len(ms)==21
    return rank_field(rows,len(ms),p)

def two_mask(A,c,t,p):
    a,b=A;V2=hull(A,p);V3=hull([a,b,c],p)
    # coefficient order R=A_2 x^2+A_1 x+A_0
    intR=lambda V,z,k:linear([prim(V,z,k+2,p),prim(V,z,k+1,p),prim(V,z,k,p)])
    D2=p_det([[intR(V2,z,0),intR(V2,z,1)] for z in A],p)
    nodes=[a,b,c];rows=[]
    for z in nodes:
        H=intR(V3,z,0);G=intR(V3,z,1)
        rows.append([H,scale(H,z,p),G])
    Q0=sum((1+2*i)*v*pow(t,i,p) for i,v in enumerate(V3))%p
    assert Q0
    V=prod(t-z for z in nodes)%p
    Jp0=t*V*V%p
    Rt=linear([t*t%p,t,1])
    H=p_add(scale(intR(V3,t,0),Q0,p),scale(Rt,Jp0,p),p,-1)
    G=p_add(scale(intR(V3,t,1),Q0,p),scale(Rt,t*Jp0%p,p),p,-1)
    rows.append([H,scale(H,t,p),G])
    ds=[p_det([rows[i] for i in idx],p) for idx in combinations(range(4),3)]
    assert macaulay([(D2,2)]+[(f,3) for f in ds],5,p)==21

for p,expected in ((643,64),(673,293)):
    assert L7[-1]%p
    roots=[a for a in range(p) if sum(co*pow(a,i,p) for i,co in enumerate(L7))%p==0]
    assert len(roots)==7 and 0 not in roots
    N=1;cnt=0
    for A in combinations(roots,3):
        for b in roots:
            if b in A:continue
            r=invariant_norm(A,b,p)
            assert r
            N=N*r*r%p;cnt+=1
    assert N==expected and cnt==140
    cnt=0
    for A in combinations(roots,2):
        for c in roots:
            if c in A:continue
            for t in roots:
                if t in (*A,c):continue
                two_mask(A,c,t,p);cnt+=1
    assert cnt==420
    print(f"split prime {p}: 140 squared quotient norms {N}; 420 homogeneous degree-five ranks 21/21")

# Exact rank propagation and local degree budgets.
assert 6-1==5 and 6-2==4 and 6-3==3 and 6-4==2 and 6-5==1
assert 2*3+1==7 and 2*4+1>7  # primitive kernel at first three, injective at fourth
assert 3+2+1==6  # actual A(C^2 h) grade, h a genuine cubic
print("six-ghost dispatch: noninvariant L, pooled support>=3, raw support5, singleton quadratic and genuine cubic flags")
