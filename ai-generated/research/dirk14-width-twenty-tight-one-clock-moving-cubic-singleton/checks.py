import sys
from fractions import Fraction as F
from itertools import product, permutations


def controls(mode):
    assert 5-1==4
    assert 4-1>2 and 4-1>1
    assert 2+1<=4 and 3+1<=5 and 4+1==5
    for n in (1,2,3,4):
        for xs in permutations((-2,-1,1,2),n):
            D=1
            for j in range(n):
                for i in range(j): D*=xs[j]-xs[i]
            assert D and all(D*x for x in xs)
    count=0
    for a,b,q in product(range(-3,4),repeat=3):
        a,b,q=F(a),F(b),F(q)
        if not a*b*q or a==q or a==b: continue
        k=(a-q)*(a-3*q)/3
        A,B=q-b,a-b
        C,D=q*q-b*b-k,a*a-b*b
        x,y=-b*b/2,-F(2,3)*b**3
        det=A*D-B*C
        du=x*D-B*y
        dv=A*y-C*x
        assert det==(a-q)*(a-3*b)*(a-b)/3
        assert du==-b*b*(a-b)*(3*a-b)/6
        assert dv==-b*b*(a-b)*(a+b-4*q)/6
        if det:
            u=-b*b*(3*a-b)/(2*(a-q)*(a-3*b))
            v=-b*b*(a+b-4*q)/(2*(a-q)*(a-3*b))
            if mode=="standard":
                assert u==du/det and v==dv/det
            else:
                assert A*u+B*v==x and C*u+D*v==y
        else: assert du
        count+=1
    assert count==150


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    controls(mode)
    print("tight moving cubic: singleton quadratic support, four distinct ghost slots and first exterior budget")
    print("150 exact signed clock controls for the first two cubic ghost tap identities")
