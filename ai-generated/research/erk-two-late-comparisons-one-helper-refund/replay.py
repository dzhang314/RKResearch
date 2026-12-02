"""Exact illustrative replay; the general proof is in README.md."""
from fractions import Fraction as Q
from functools import lru_cache

def col(A, x):
    return tuple(sum(a*t for a, t in zip(row, x)) for row in A)

def prod(xs):
    r = Q(1)
    for x in xs:
        r *= x
    return r

def weights(A, b, p):
    trees = [[()], [()]]
    for m in range(2, p+1):
        pool = [u for level in trees[1:] for u in level]
        def size(u):
            return 1+sum(map(size, u))
        def forests(start, n):
            if n == 0:
                yield ()
            else:
                for i in range(start, len(pool)):
                    d = size(pool[i])
                    if d <= n:
                        for rest in forests(i, n-d):
                            yield (pool[i],)+rest
        trees.append(list(forests(0, m-1)))

    @lru_cache(None)
    def phi(u):
        return tuple(prod(vs) for vs in zip(*(col(A, phi(t)) for t in u))) \
            if u else (Q(1),)*len(A)

    return [sum(x*y for x,y in zip(b, phi(u)))
            for level in trees[1:] for u in level]

def case(sig5, sig6, expected_zero):
    # 0-based here: early 0..3, omitted 4,5, terminal 6.
    A = [[Q(0) for _ in range(7)] for _ in range(7)]
    A[1][0] = Q(1,2)
    A[2][:2] = [Q(1,5), Q(7,15)]
    A[3][:3] = [Q(1,4), Q(1,10), -Q(1,60)]
    q = [1,-4,3,0,0,0,0]
    for late, peer, sig in [(4,1,sig5),(5,2,sig6)]:
        A[late] = [a+sig*d for a,d in zip(A[peer],q)]
    A[5][4] += Q(7,12)
    A[5][1] -= Q(7,12)
    b = [Q(t) for t in (2,3,5,-1,4,-2)] + [Q(2,3)]
    c = [sum(a) for a in A[:6]] + [Q(1)]
    assert c == [0,Q(1,2),Q(2,3),Q(1,3),Q(1,2),Q(2,3),1]
    for j in range(6):
        A[6][j] = (b[j]*(1-c[j])-sum(b[i]*A[i][j] for i in range(6)))/b[6]
    assert sum(A[6]) == 1
    assert all(sum(b[i]*A[i][j] for i in range(7))==b[j]*(1-c[j])
               for j in range(7))
    assert sum(q)==sum(qj*cj for qj,cj in zip(q,c))==0
    for late, peer in [(4,1),(5,2)]:
        for x in [(Q(1),)*7, c, tuple(a*a for a in c), col(A,c)]:
            assert x[late]==x[peer]
    # P fills the omitted coordinates by their exact earlier clock peers.
    for i in range(4):
        x = [Q(j==i) for j in range(7)]
        x[4],x[5] = x[1],x[2]
        Ax = col(A,x)
        assert Ax[4]-Ax[1]==sig5*q[i] and Ax[5]-Ax[2]==sig6*q[i]
    D0 = b[4]*sig5+b[5]*sig6
    D1 = b[4]*(1-c[4])*sig5+b[5]*(1-c[5])*sig6
    assert (D0==0,D1==0)==expected_zero
    omega = Q(5,7)
    tau = omega*(1-c[5])/b[6]
    alpha = D1/(omega*(1-c[5]))
    eps = (D0-omega*alpha)/b[6]
    Z = [row[:4]+[Q(0),Q(0)] for row in A[:4]]
    Z.append([A[2][j]+alpha*q[j] for j in range(4)]+[Q(0),Q(0)])
    zT = A[6][:4].copy()
    zT[1] += A[6][4]
    zT[2] += A[6][5]-tau
    Z.append([zT[j]+eps*q[j] for j in range(4)]+[tau,Q(0)])
    bZ = b[:4]
    bZ[1] += b[4]
    bZ[2] += b[5]-omega
    bZ += [omega,b[6]]
    assert [sum(row) for row in Z] == c[:4]+[c[5],c[6]]
    assert all(Z[i][j]==0 for i in range(6) for j in range(i,6))
    orig=weights(A,b,5)
    new=weights(Z,bZ,5)
    assert len(orig)==len(new)==17 and orig==new

case(Q(2),-Q(3),(False,False))
case(Q(1),Q(2),(True,False))
case(Q(1),Q(3),(False,True))
case(Q(0),Q(0),(True,True))
print("EXACT: 4 literal-helper illustrations x 17 rooted weights, including single and double cancellations")
