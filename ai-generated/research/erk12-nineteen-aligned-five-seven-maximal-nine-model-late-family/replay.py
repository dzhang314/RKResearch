#!/usr/bin/env python3
"""Exact fixed clock-family receipt for delayed one-model bad heads."""
from itertools import permutations
from math import prod

P = 100003
ROOTS = (1065, 36075, 50002, 63929, 98939)
SITES = (0, *ROOTS, 1)
D = (-1, 20, -120, 300, -330, 132)


def fp(x):
    return x % P


def inv(x):
    return pow(fp(x), -1, P)


def coeff(a, j):
    return a[j] if j < len(a) else 0


def add(a, b):
    return [fp(coeff(a, j) + coeff(b, j)) for j in range(max(len(a), len(b)))]


def scale(z, a):
    return [fp(z*v) for v in a]


def mul(a, b):
    return [fp(sum(coeff(a, i)*coeff(b, j-i) for i in range(j+1)))
            for j in range(len(a)+len(b)-1)]


def factor(roots):
    a = [1]
    for r in roots:
        a = mul(a, [-r, 1])
    return a


def eval_poly(a, x):
    return fp(sum(v*pow(fp(x), i, P) for i, v in enumerate(a)))


def moment(a, x, mark=0):
    return fp(sum(v*inv(i+mark+1)*pow(fp(x), i+mark+1, P) for i, v in enumerate(a)))


def hull_prime(sites, z):
    return fp(prod(z-w for w in sites if w != z))


def determinant(a):
    a = [r[:] for r in a]
    d = 1
    for j in range(len(a)):
        pivot = next((r for r in range(j, len(a)) if fp(a[r][j])), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            d = -d
        u = fp(a[j][j])
        d = fp(d*u)
        for r in range(j+1, len(a)):
            q = fp(a[r][j]*inv(u))
            a[r] = [fp(w-q*v) for w, v in zip(a[r], a[j])]
    return fp(d)


def sylvester(a, b):
    assert len(a) == len(b) == 5
    return determinant([[0]*j + c + [0]*(3-j) for c in (a,b) for j in range(4)])


def interpolate(xs, values):
    ans = [0]
    for x, value in zip(xs, values):
        ans = add(ans, scale(value*inv(hull_prime(xs, x)), factor([z for z in xs if z != x])))
    return ans


def trim(g):
    while g and g[-1] == 0:
        g.pop()
    return g


def remainder(a,b):
    a = a[:]
    scale_b = inv(b[-1])
    while len(a) >= len(b):
        j = len(a)-len(b)
        c = fp(a[-1]*scale_b)
        for i,v in enumerate(b):
            a[i+j] = fp(a[i+j]-c*v)
        trim(a)
    return a


def resultant(a,b):
    """Resultant of unpadded ascending polynomials over the stated prime."""
    a,b = trim(a[:]),trim(b[:])
    if not a or not b:
        return 0
    ans=1
    while len(b)>1:
        n,m=len(a)-1,len(b)-1
        r=remainder(a,b)
        if not r:
            return 0
        ans=fp(ans*(-1 if n*m%2 else 1)*pow(b[-1],n-(len(r)-1),P))
        a,b=b,r
    return fp(ans*pow(b[0],len(a)-1,P))


def padded_sylvester(a,b):
    n,m=len(a)-1,len(b)-1
    return determinant([[0]*j+a+[0]*(m-1-j) for j in range(m)] +
                       [[0]*j+b+[0]*(n-1-j) for j in range(n)])


def synthetic(a,r):
    out=[0]*(len(a)-1)
    carry=0
    for j in range(len(out)-1,-1,-1):
        out[j]=carry=fp(a[j+1]+r*carry)
    assert fp(a[0]+r*carry)==0
    return out


def bezout3(ga,gb):
    m=[[0]*3 for _ in range(3)]
    for i in range(1,4):
        for j in range(i):
            for k in range(i-j):
                m[i-1-k][j+k]=fp(m[i-1-k][j+k]+ga[i]*gb[j]-gb[i]*ga[j])
    return m


def check_one(xs,weights):
    alpha,x1,x2,x3,x4=xs
    late=(x2,x3,x4)
    f=factor([0,1-alpha,1-x3,1-x4])
    r={x:fp(weights[x]*x*(x-x1)*moment(f,1-x)) for x in late}
    H4=factor([alpha,*late])
    JH=moment(H4,x1,1)
    basis=[]
    for u,v in [(1,0),(0,1)]:
        y=fp(-(u*r[x3]+v*r[x4])*inv(r[x2]))
        g=interpolate((alpha,*late),[0,y,u,v])
        G=add(g,scale(-moment(g,x1,1)*inv(JH),H4))
        assert moment(G,x1,1)==0 and eval_poly(G,alpha)==0
        basis.append(synthetic(G,alpha))
    ga,gb=basis
    c=bezout3(ga,gb)
    A=trim(add(add(scale(inv(2),c[0]),scale(alpha*inv(3),c[1])),
               scale(alpha*alpha*inv(4),c[2])))
    Z=trim(add(add(scale(inv(2),c[0]),[0]+scale(inv(3),c[1])),
               [0,0]+scale(inv(4),c[2])))
    assert [len(g)-1 for g in (trim(ga[:]),trim(gb[:]),A,Z)]==[3,3,2,4]
    rs=[r[x2],JH,ga[-1],gb[-1],resultant(ga,gb),A[-1],Z[-1]]
    assert all(rs)
    assert rs[4]==padded_sylvester(ga,gb)*(-1)**(3*3)%P
    return rs


def main():
    assert all(P%d for d in range(2,317))
    assert len(set(ROOTS))==5 and not set(ROOTS).intersection((0,1))
    assert fp(D[-1]) and all(eval_poly(D,x)==0 for x in ROOTS)
    weights={x:fp(moment(factor([u for u in SITES if u!=x]),1)*inv(hull_prime(SITES,x)))
             for x in SITES}
    assert list(weights.values())==[97622,45424,95152,23620,95152,45424,97622]
    data=[check_one(xs,weights) for xs in permutations(ROOTS)]
    assert len(data)==120
    out=[fp(prod(v)) for v in zip(*data)]
    assert out==[91278,18815,35250,35250,8929,42176,4519],out
    print("EXACT: 120 late-safe fixed clock charts; leaders and cubic-pair gcd products",out,
          "modulo 100003")


if __name__=="__main__":
    main()
