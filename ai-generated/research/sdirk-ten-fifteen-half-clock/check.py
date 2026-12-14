"""Rank certificate for smoothness of all five boundary-profile cubics."""
from itertools import combinations, permutations

if not __debug__:
    raise RuntimeError("Run without Python optimization")


def check(p):
    assert p > 10 and all(p % i for i in range(2,p))

    def inv(x):
        return pow(x,-1,p)

    def mul(f,g):
        out=[0]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):
                out[i+j]=(out[i+j]+x*y)%p
        return out

    def ev(f,x):
        return sum(c*pow(x,i,p) for i,c in enumerate(f))%p

    def J(f):
        return [0]+[c*inv(i+1)%p for i,c in enumerate(f)]

    def match(f,g):
        return ev(J(mul(f,g)),1)

    def monomials(n):
        return [(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)]

    def rank(rows):
        rows=[list(r) for r in rows]
        used=0
        for j in range(len(rows[0])):
            pick=next((k for k in range(used,len(rows)) if rows[k][j]),None)
            if pick is None:
                continue
            rows[used],rows[pick]=rows[pick],rows[used]
            c=inv(rows[used][j])
            for k in range(used+1,len(rows)):
                q=c*rows[k][j]
                rows[k]=[(a-q*b)%p for a,b in zip(rows[k],rows[used])]
            used+=1
        return used

    P5=[-inv(252),5*inv(42),-5*inv(6),20*inv(9),-5*inv(2),1]
    nodes=[a for a in range(p) if ev(P5,a)==0]
    assert len(nodes)==5
    def cardinal(a):
        f=[1]
        for b in nodes:
            if a!=b:
                f=mul(f,[-b,1])
        return [c*inv(ev(f,a))%p for c in f]

    weights={a:ev(J(cardinal(a)),1) for a in nodes}
    integrals={(a,b):ev(J(cardinal(b)),a) for a in nodes for b in nodes}
    def determinant(rows):
        cubic={e:0 for e in monomials(3)}
        for perm in permutations(range(3)):
            sign=(-1)**sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))
            for k in range(3):
                for l in range(3):
                    for m in range(3):
                        e=tuple((k,l,m).count(j) for j in range(3))
                        d=rows[0][perm[0]][k]*rows[1][perm[1]][l]*rows[2][perm[2]][m]
                        cubic[e]=(cubic[e]+sign*d)%p
        return cubic

    for a in nodes:
        assert a not in (0,1)
        def make_basis(moment):
            base=[-a,1]
            assert moment(base)
            ans=[]
            for i in range(1,4):
                f=[0]*i+base
                q=moment(f)*inv(moment(base))
                f[0]=(f[0]+q*a)%p
                f[1]=(f[1]-q)%p
                assert ev(f,a)==moment(f)==0
                ans.append(f)
            return ans
        F=make_basis(lambda f:(ev(J(f),1)-ev(J(f),a))%p)
        G=make_basis(lambda f:ev(J(f),a))
        rows=[
            [[match(f,g) for f in F] for g in G],
            [[match([0]+f,g) for f in F] for g in G],
            [[match(f,J(g)) for f in F] for g in G],
        ]
        cubic=determinant(rows)
        retained=[b for b in nodes if b!=a]
        kernels={
            b:(weights[b]-integrals[a,b])%p for b in retained
        },{b:integrals[a,b] for b in retained}
        assert all(v for table in kernels for v in table.values())
        partition_tests=[]
        for b,c in combinations(retained,2):
            d,e=[x for x in retained if x not in (b,c)]
            left={b:kernels[0][c],c:-kernels[0][b]}
            right={d:kernels[1][e],e:-kernels[1][d]}
            test=sum(weights[i]*v*integrals[i,j]*w for i,v in left.items() for j,w in right.items())%p
            partition_tests.append(test)

        # For fixed location of the extra clock, check that its cubic
        # cannot be proportional to the original primitive cubic.
        def gauss_row(n):
            return [[sum(weights[d]*pow(d,n,p)*ev(f,d)*ev(g,d)
                         for d in retained)%p for f in F] for g in G]
        clock_cubics=[determinant(rows[:2]+[gauss_row(i)]) for i in (2,3)]
        family_rank=rank([list(q.values()) for q in [cubic]+clock_cubics])
        assert family_rank==3
        cert=[]
        for j in range(3):
            for e in monomials(2):
                row={d:0 for d in monomials(4)}
                for d,c in cubic.items():
                    if d[j]:
                        t=tuple(d[i]+e[i]-int(i==j) for i in range(3))
                        row[t]=(row[t]+d[j]*c)%p
                cert.append([row[d] for d in monomials(4)])
        r=rank(cert)
        assert r==15
        assert all(partition_tests)
        print("p=%4d  a=%4d  gradient rank=%d  cubic family rank=%d  Gauss split residues=%s" %
              (p,a,r,family_rank,partition_tests))


for prime in (269,313):
    check(prime)
print("PASS: smooth cubic, finite fixed-clock fibers, and nonzero link at all five Gauss nodes.")
