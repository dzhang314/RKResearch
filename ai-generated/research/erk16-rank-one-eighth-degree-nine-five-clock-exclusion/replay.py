#!/usr/bin/env python3
"""Exact projected-degree certificates for the generic degree-nine live hull."""
from fractions import Fraction as F
from math import comb, lcm
from flint import fmpz_mpoly_ctx, nmod_mpoly_ctx

ctx = fmpz_mpoly_ctx.get(("z", "r"))
z, r = ctx.gens()

def orthogonal(n):
    f = [F((-1)**(n-i)*comb(n,i)*comb(n+1+i,n), comb(2*n+1,n))
         for i in range(n+1)]
    assert f[-1] == 1
    assert all(sum(c/F(i+j+2) for i,c in enumerate(f)) == 0 for j in range(n))
    return f

p2, p3, p4 = (orthogonal(n) for n in (2,3,4))

def poly_mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    return v

# The normalized second-stage primitive of p_n, multiplied by 3780.
A2 = [189*(-3),189*4]
A3 = [18*12,18*(-44),18*35]
A4 = [5*(-15),5*100,5*(-190),5*108]
for p, A in zip((p2,p3,p4), (A2,A3,A4)):
    f = poly_mul(p,[-1,1])
    val = [0,0]+[3780*c/(i+2) for i,c in enumerate(f)]
    assert val == poly_mul([0,0,1,-2,1],A)

sc = lcm(*(t.denominator for row in (p2,p3,p4) for t in row))
p2,p3,p4 = ([int(sc*v) for v in row] for row in (p2,p3,p4))
d = lcm(*((i+e+j+2)*(i+e+j+3)
          for i in range(7) for e in range(3) for j in range(6)))

def moment(j,e,F):
    return sum(f*z**i * (d//((i+e+j+2)*(i+e+j+3))) for i,f in enumerate(F))

def matrix(exception):
    if exception:
        re = F(3,4)
        _, a3, a4 = (sum(c*re**i for i,c in enumerate(A)) for A in (A2,A3,A4))
        assert a3 == -F(189,8) and a4 == -F(105,16)
        a = [a3*p4[i]-(a4*p3[i] if i<4 else 0) for i in range(5)]
        b = [a3*p2[i] if i<3 else 0 for i in range(5)]
        a,b = (poly_mul(v,[re,-1-re,1]) for v in (a,b))
        sc = lcm(*(v.denominator for v in [*a,*b]))
        a,b = ([int(sc*v) for v in row] for row in (a,b))
    else:
        a2,a3,a4 = (sum(c*r**i for i,c in enumerate(A)) for A in (A2,A3,A4))
        a = [a2*p4[i]-(a4*p2[i] if i<3 else 0) for i in range(5)]
        b = [(a2*p3[i] if i<4 else 0)-(a3*p2[i] if i<3 else 0) for i in range(5)]
        a,b = (poly_mul(v,[r,-1-r,1]) for v in (a,b))
    return [[moment(j,e,F) for e in (2,1,0) for F in (a,b)] for j in range(6)]

def det(A):
    B = [row.copy() for row in A]
    sign,prev = 1,1
    for i in range(len(B)-1):
        if not B[i][i]:
            j = next((j for j in range(i+1,len(B)) if B[j][i]),None)
            if j is None: return 0*z
            B[i],B[j] = B[j],B[i]
            sign = -sign
        pivot = B[i][i]
        for j in range(i+1,len(B)):
            for k in range(i+1,len(B)):
                value,rem = divmod(pivot*B[j][k]-B[j][i]*B[i][k],prev)
                assert rem == 0
                B[j][k] = value
            B[j][i] = 0*z
        prev = pivot
    return sign*B[-1][-1]

def saturate(f, factors):
    assert f
    for v in factors:
        while True:
            q,rem = divmod(f,v)
            if rem: break
            f=q
    f,rem = divmod(f,f.content())
    assert rem == 0
    return f

def rank_one_min(K,row,i=0,j=2):
    W = [v for i,v in enumerate(K) if i!=row]
    C = {q:(-1)**q*det([[v for k,v in enumerate(w) if k!=q] for w in W])
         for q in (i,i+1,j,j+1)}
    return C[i]*C[j+1]-C[i+1]*C[j]

def sylvester_bound(f,g,degree):
    # A maximum coefficient-degree assignment bounds determinant degree.
    # The same calculation with negative orders bounds negative valuation.
    def weights(p):
        vals = [None]*(p.degrees()[0]+1)
        for (i,j), c in p.to_dict().items():
            if vals[i] is None:
                vals[i] = j
            else:
                vals[i] = max(vals[i],j) if degree else min(vals[i],j)
        return [(-10**6 if k is None else (k if degree else -k)) for k in vals]
    aa,bb = weights(f),weights(g)
    m,n = len(aa)-1,len(bb)-1
    k = m+n
    table = [[-10**6]*k for _ in range(k)]
    for i in range(n):
        table[i][i:i+m+1] = aa
    for i in range(m):
        table[n+i][i:i+n+1] = bb
    # Minimum assignment for the negative Sylvester weight table.
    U,V,P,J = ([0]*(k+1) for _ in range(4))
    for i in range(1,k+1):
        P[0],pos = i,0
        minv,seen = [10**9]*(k+1),[False]*(k+1)
        while True:
            seen[pos] = True
            x,delta,new = P[pos],10**9,None
            for y in range(1,k+1):
                if seen[y]: continue
                dist = -table[x-1][y-1]-U[x]-V[y]
                if dist<minv[y]:
                    minv[y],J[y] = dist,pos
                if minv[y]<delta:
                    delta,new = minv[y],y
            for y in range(k+1):
                if seen[y]:
                    U[P[y]] += delta
                    V[y] -= delta
                else:
                    minv[y] -= delta
            pos = new
            if not P[pos]: break
        while pos:
            y = J[pos]
            P[pos],pos = P[y],y
    bound = -sum(U[1:])-sum(V[1:])
    assert all(-U[i+1]-V[j+1]>=table[i][j] for i in range(k) for j in range(k))
    assert bound == sum(table[P[j]-1][j-1] for j in range(1,k+1))
    return bound

factors = [z,r,r-1,4*r-3,z-1,z-r]
K = matrix(False)
D = saturate(det(K),factors)
assert D.degrees() == (18,15)
prime=65521
assert all(prime%i for i in range(2,256))
mc = nmod_mpoly_ctx.get(("z","r"),modulus=prime)
mr = mc.gen(1)
modular = lambda A: mc.from_dict(A.to_dict())
results = []
for omitted,i,j,projected,cleared in [(5,0,2,914,124),(5,0,4,920,130),
                                        (5,2,4,926,136),(0,0,2,914,124)]:
    Q = saturate(rank_one_min(K,omitted,i,j),factors)
    assert Q.degrees() == (40,25)
    ceiling = sylvester_bound(D,Q,True)
    minimum_val = -sylvester_bound(D,Q,False)
    assert (ceiling,minimum_val)==(projected,cleared)
    f,g = modular(D),modular(Q)
    assert f.degrees()[0]==18 and g.degrees()[0]==40
    result = f.resultant(g,"z")
    assert result.degrees()==(0,projected)
    rem, residual = divmod(result,mr**cleared)
    assert residual==0 and rem.degrees()==(0,790)
    results.append(rem)
    print(f"row {omitted}, columns {i},{j}: degree {projected} preserved, "
          f"order at r=0 at least {cleared}, cleared degree 790 at {prime}")
common = results[0]
for g in results[1:]:
    common=common.gcd(g)
assert common.total_degree()==0
print("generic characteristic-zero exclusion by leading-unit transfer")

K = matrix(True)
D = saturate(det(K),[z,z-1,4*z-3])
Q = saturate(rank_one_min(K,5),[z,z-1,4*z-3])
assert D.degrees()==(18,0) and Q.degrees()==(36,0)
assert D.gcd(Q).total_degree()==0
print("r=3/4: exact degrees 18 and 36, characteristic-zero gcd constant")