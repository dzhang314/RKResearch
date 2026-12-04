from itertools import combinations
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx

def grid(x):
    q=(x*(x-1))**8
    for _ in range(9):
        q=q.derivative()
    assert q.degree()==7
    return q/q[7]

def main():
    p=103
    k=fq_default_ctx(p,4,"w")
    poly=fq_default_poly_ctx(k)
    x=poly.gen()
    X=fmpq_poly([0,1])
    rational=grid(X)
    assert all((X*(1-X)*rational*X**i).integral()(1)==0 for i in range(7))
    assert all(int(c.denominator)%p for c in rational)
    actual=grid(x)
    assert actual==poly([k(int(c.numerator)%p)/k(int(c.denominator)%p) for c in rational])
    roots=[r for r,m in actual.roots() if m==1]
    z,one=k(0),k(1)
    assert len(roots)==7 and len(set(roots))==7 and z not in roots and one not in roots
    n=0
    for subset in combinations(roots,4):
        Q=x*(x-one)
        for r in subset:
            Q*=x-r
        for a in [r for r in roots if r not in subset]:
            stop=sum((Q[j]*a**(j+1)/k(j+1) for j in range(Q.degree()+1)),z)
            assert stop!=z,(a,subset)
            n+=1
    assert n==105
    print("Prime 103, degree-four splitting field: seven simple interior-grid roots.")
    print("Endpoint factor 1 and four interior factors, complementary interior receiver: 105/105 nonzero stops.")

if __name__=="__main__":
    main()
