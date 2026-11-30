#!/usr/bin/env python3
"""Exact finite replay for the affine singleton-correction pencil.

The only inputs specialized are the six roots of a fixed integral
polynomial. The free parameter stays formal throughout.
"""
from itertools import permutations
from math import isqrt, lcm, prod
try:
    from flint import nmod_mat, nmod_poly
except ImportError:
    nmod_mat = nmod_poly = None

D = (1,-27,225,-825,1485,-1287,429)
# Last (free) variable R_63 occurs at the final index.
T_POS = tuple((j,k) for j in (4,5,6) for k in range(j-2))
PIVOT_INDICES = ((1,0),)+tuple((i,j) for i in range(1,6)
                              for j in range(6-i) if (i,j)!=(1,0))
EXPECTED = {
    202751: (94735,195805),
    202987: (111831,86835),
}

def inv(x,p):
    assert x%p
    return pow(x,-1,p)

def cf(f,i):
    return f[i] if i<len(f) else 0

def trim(f):
    f=list(f)
    while f and not f[-1]:
        f.pop()
    return f

def ev(f,y,p):
    r=0
    for v in reversed(f):
        r=(r*y+v)%p
    return r

def add(f,g,p):
    return trim((cf(f,i)+cf(g,i))%p for i in range(max(len(f),len(g))))

def smul(f,a,p):
    return trim(a*x%p for x in f)

def mul(f,g,p):
    if not f or not g:
        return []
    r=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            r[i+j]=(r[i+j]+x*y)%p
    return trim(r)

def product(seq,p):
    r=[1]
    for f in seq:
        r=mul(r,f,p)
    return r

def primitive(f,y,p):
    assert len(f)<=7
    direct=sum(v*pow(y,i+1,p)*inv(i+1,p) for i,v in enumerate(f))%p
    denomin=lcm(*range(1,len(f)+1))
    integral=[0]+[v*(denomin//(i+1)) for i,v in enumerate(f)]
    assert ev(integral,y,p)==direct*denomin%p
    if nmod_poly is not None:
        assert int(nmod_poly(integral,p)(y))==direct*denomin%p
    return direct

def fixed_roots(p):
    assert p>14 and all(p%d for d in range(2,isqrt(p)+1))
    roots=tuple(r for r in range(p) if ev(D,r,p)==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert all((1-r)%p in roots for r in roots)
    assert smul(product(([-r,1] for r in roots),p),429,p)==[x%p for x in D]
    no_half=tuple((2*b-a)%p for a,b in permutations(roots,2))
    assert len(no_half)==30 and all(no_half)
    return roots,prod(no_half)%p

def bareiss(A):
    """Exact determinant over integers, independently of modular pivots."""
    n=len(A)
    assert n and all(len(row)==n for row in A)
    a=[row[:] for row in A]
    previous,sign=1,1
    for j in range(n-1):
        k=next((i for i in range(j,n) if a[i][j]),None)
        if k is None:
            return 0
        if k!=j:
            a[j],a[k]=a[k],a[j]
            sign=-sign
        pivot=a[j][j]
        for i in range(j+1,n):
            old=a[i][j]
            for h in range(j+1,n):
                v=a[i][h]*pivot-old*a[j][h]
                assert v%previous==0
                a[i][h]=v//previous
            a[i][j]=0
        previous=pivot
    return sign*a[-1][-1]

def gauss_affine(A,rhs,p):
    """Two right-hand sides, scalar and linear coefficient, no guess at t."""
    n=len(A)
    aug=[r[:]+b[:] for r,b in zip(A,rhs)]
    det=1
    for j in range(n):
        k=next(i for i in range(j,n) if aug[i][j])
        if k!=j:
            aug[j],aug[k]=aug[k],aug[j]
            det=-det
        pivot=aug[j][j]
        det=det*pivot%p
        pinv=inv(pivot,p)
        aug[j]=[v*pinv%p for v in aug[j]]
        for i in range(n):
            if i==j:
                continue
            f=aug[i][j]
            if f:
                aug[i]=[(a-f*b)%p for a,b in zip(aug[i],aug[j])]
    assert det and det==bareiss(A)%p
    coeffs=[r[-2:] for r in aug]
    for row,b in zip(A,rhs):
        assert all(sum(a*z[k] for a,z in zip(row,coeffs))%p==b[k] for k in (0,1))
    if nmod_mat is not None:
        M=nmod_mat(A,p)
        assert int(M.det())==det
        other=M.solve(nmod_mat(rhs,p))
        assert coeffs==[[int(other[i,j]) for j in (0,1)] for i in range(n)]
    return coeffs,det

def leading_sylvester(f,g,m,n,p):
    """Fixed formal degrees m,n, with both leading coefficients guarded."""
    assert len(f)==m+1 and len(g)==n+1
    A=[[0]*j+f[::-1]+[0]*(n-1-j) for j in range(n)]
    A.extend([0]*j+g[::-1]+[0]*(m-1-j) for j in range(m))
    ret=bareiss(A)%p
    if nmod_mat is not None:
        assert ret==int(nmod_mat(A,p).det())
        assert ret==int(nmod_poly(f,p).resultant(nmod_poly(g,p)))
    return ret

def discrepancy(f,y,T,ell,u,p):
    vals=[]
    for k in (0,1):
        subtotal=sum(cf(f,j)*ev([r[k] for r in T[j]],y,p) for j in (4,5,6))
        vals.append((subtotal-ev(f,u,p)*ev([r[k] for r in ell],y,p))%p)
    return vals

def pencil(nodes,u,p):
    equations=[]
    for i,j in PIVOT_INDICES:
        y=nodes[i-1]
        f=[0]*j+product(([-r,1] for r in (0,*nodes[:i])),p)
        assert len(f)==i+j+2<=7 and all(ev(f,r,p)==0 for r in (0,*nodes[:i]))
        J=primitive(f,y,p)
        weights=[J if i==k else 0 for k in range(1,6)]
        h=ev(f,u,p)
        equations.append(weights+[-h,-y*h]+[cf(f,j)*pow(y,k,p) for j,k in T_POS])
    assert len(equations)==15 and all(len(r)==16 for r in equations)
    M=[[x%p for x in r[1:-1]] for r in equations[1:]]
    rhs=[[(-r[0])%p,(-r[-1])%p] for r in equations[1:]]
    s,det=gauss_affine(M,rhs,p)
    B=[[1,0]]+s[:4]
    ell=s[4:6]
    T={4:s[6:8],5:s[8:11],6:s[11:]+[[0,1]]}
    return B,ell,T,det

def anchored_cardinal(nodes,i,j,p):
    assert 0<=j<=i
    xs=nodes[:i+1]
    f=product(([-r,1] for r in (0,*[x for k,x in enumerate(xs) if k!=j])),p)
    f=smul(f,inv(ev(f,xs[j],p),p),p)
    assert len(f)==i+2 and not ev(f,0,p)
    assert all(ev(f,x,p)==int(k==j) for k,x in enumerate(xs))
    return f

def cleared_difference(nodes,indices,B,ell,T,u,p):
    m=max(indices)+1
    r=[]
    for i in indices:
        y=nodes[i]
        n=[]
        for j in range(i+1):
            f=anchored_cardinal(nodes,i,j,p)
            A=add(smul(B[i],primitive(f,y,p),p),discrepancy(f,y,T,ell,u,p),p)
            n=add(n,mul(A,product((B[k] for k in range(m) if k!=j),p),p),p)
        z=inv(prod(y-nodes[k] for k in indices if k!=i),p)
        r=add(r,smul(n,z,p),p)
    assert len(r)<=m+1
    return r

def run(p,expect):
    roots,half_product=fixed_roots(p)
    matrix_total,primitive_total,head_total,final_total=1,1,1,1
    count=0
    for nodes in permutations(roots):
        count+=1
        u=nodes[0]*inv(2,p)%p
        assert u not in (0,1,*roots)
        B,ell,T,det=pencil(nodes,u,p)
        matrix_total=matrix_total*det%p
        f=product(([-r,1] for r in (0,*nodes[:4])),p)
        assert len(f)==6
        for y in nodes[:4]:
            J=primitive(f,y,p)
            assert J,(p,nodes,y)
            primitive_total=primitive_total*J%p
        for y in (*nodes[4:],1,u):
            a=discrepancy(f,y,T,ell,u,p)
            b=discrepancy([0]+f,y,T,ell,u,p)
            d=(a[0]*b[1]-a[1]*b[0])%p
            assert d,(p,nodes,y,a,b)
            assert bareiss([a,b])%p==d
            if nmod_mat is not None:
                assert int(nmod_mat([a,b],p).det())==d
            head_total=head_total*d%p
        f4=cleared_difference(nodes,(0,1,2,3),B,ell,T,u,p)
        f5=cleared_difference(nodes,(0,1,2,4),B,ell,T,u,p)
        ret=leading_sylvester(f4,f5,4,5,p)
        assert ret,(p,nodes,f4,f5)
        final_total=final_total*ret%p
    assert count==720 and (head_total,final_total)==expect
    print(f"{p}: {count} square 14x14 determinants product {matrix_total}; no-half product {half_product}.")
    print(f"  {4*count} repeated-clean primitives product {primitive_total}; "
          f"{4*count} head determinants product {head_total}.")
    print(f"  {count} degree-(4,5) Sylvester determinants product {final_total}.")

if __name__=="__main__":
    for p,expect in EXPECTED.items():
        run(p,expect)
    print("Exact integer Bareiss and finite modular arithmetic agree"
          + (" with independent FLINT." if nmod_mat is not None else "."))
