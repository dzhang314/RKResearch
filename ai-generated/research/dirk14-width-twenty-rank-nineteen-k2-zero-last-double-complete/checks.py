from itertools import combinations, permutations, product
from math import comb, isqrt, prod
import sys


def determinant(rows, p):
    return sum((-1)**sum(t[i]>t[j] for i,j in combinations(range(3),2)) *
               prod(rows[i][t[i]] for i in range(3)) for t in permutations(range(3)))%p


def clock_roles(mode):
    L = [(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    data = (
        (643,(69,101,265,322,379,543,575)),
        (1321,(86,267,486,661,836,1055,1236)),
        (2819,(492,824,1107,1410,1713,1996,2328)),
    )
    for p,want in data:
        assert all(p%j for j in range(2,isqrt(p)+1))
        assert L[-1]%p and all(p%j for j in (2,3,4))
        def ev(f,x):
            y = 0
            for a in reversed(f):
                y = (y*x+a)%p
            return y
        roots = tuple(x for x in range(p) if not ev(L,x))
        assert roots == want and 0 not in roots and 1 not in roots
        assert all(ev([j*L[j] for j in range(1,8)],x) for x in roots)
        cnt = 0
        for a0,b0 in permutations(roots,2):
            for j in range(3):
                xs = [a0,b0]
                xs.insert(j,1)
                a,b,c = xs
                if mode == "standard":
                    assert (2*a*b*(a+b)+c*(a*a+b*b-6*a*b))%p
                else:
                    inv = lambda k: pow(k,-1,p)
                    def J(x):
                        return (x**3*inv(3)-(a+b)*x*x*inv(2)+a*b*x)%p
                    def Jx(x):
                        return (x**4*inv(4)-(a+b)*x**3*inv(3)+a*b*x*x*inv(2))%p
                    assert determinant([(J(x),x*J(x),Jx(x)) for x in xs],p)
                cnt += 1
        assert cnt==126


def graph_controls(mode):
    count = []
    for n in (2,3,4):
        edges = [(j,i) for i in range(n) for j in range(i)]
        passed = 0
        for clean in (*range(1,n-1),None):
            if n-2-int(clean is not None)>1:
                continue
            for signs in product((-1,0,1),repeat=len(edges)):
                M = [[0]*n for _ in range(n)]
                for i in range(n):
                    M[i][i]=(-1)**i*(i+1)
                for (j,i),v in zip(edges,signs):
                    M[i][j]=v
                if clean is not None and M[clean][0]:
                    continue
                y = n-1
                if mode == "standard":
                    P = M
                    reads = []
                    for _ in range(3):
                        reads.append(P[y][0])
                        P = [[sum(a*b for a,b in zip(r,c)) for c in zip(*M)] for r in P]
                    incoming = [frozenset(j for j in range(i) if M[i][j]) for i in range(n)]
                    anc = set(incoming[y])
                    while True:
                        new = anc.union(*(incoming[i] for i in anc))
                        if new==anc:
                            break
                        anc = new
                    no_path = 0 not in anc
                else:
                    reads = [M[y][0],sum(M[y][j]*M[j][0] for j in range(n)),
                             sum(M[y][j]*M[j][i]*M[i][0] for i,j in product(range(n),repeat=2))]
                    no_path = not any(prod(M[w][v] for v,w in zip((0,*mid),(*mid,y)))
                                     for k in range(n-1) for mid in combinations(range(1,y),k))
                if any(reads):
                    continue
                assert no_path
                assert any(o.index(y)<o.index(0) and
                           all(not M[i][j] or o.index(j)<o.index(i) for j,i in edges)
                           for o in permutations(range(n)))
                passed += 1
        count.append(passed)
    return count


if __name__ == "__main__":
    mode, = sys.argv[1:]
    assert mode in ("standard","direct")
    clock_roles(mode)
    assert graph_controls(mode)==[1,8,82]
    print("reflected complement 1 excluded: all 126 ordered roles at 643, 1321 and 2819")
    print("signed path controls: exact principal powers, no path and causal reordering")
