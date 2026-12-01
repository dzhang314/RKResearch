"""True cubic forward-decoder source spans, not nominal degree-counting."""
from pathlib import Path
import sys
import sympy as S
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"erk12-twenty-one-stage-mixing"))
from head import X, alpha, old_head, level, size, fact, evaluation

Q = S.Rational

def main():
    A,b=old_head()
    A[1][0]=alpha
    for row in A[2:]:
        w=row[1]
        row[1]=w/(3*alpha)
        row[0]+=w-row[1]
    c=list(map(sum,A))
    e=lambda j,n:[int(j==i)for i in range(n)]
    M=S.Matrix([
        e(0,4),[1]*4,[Q(1,j+1)for j in range(4)],[Q(1,j+2)for j in range(4)]])
    D=M.inv()*S.Matrix([e(0,8),e(7,8),b+[0],[u*x for u,x in zip(b,c,strict=True)]+[0]])
    phi,_=evaluation(A+[b])
    K=X*(X-1)*(X**2-X+Q(1,5))
    z3=X*(X-1)*(2*X-1)
    def rho(t):
        n=size(t)
        return S.Poly(S.expand(Q(n,fact(t))*X**(n-1)-
                      sum(u*X**j for j,u in enumerate(D*S.Matrix(phi(t))))),X)
    for n in range(1,7):
        for t in level[n]:
            assert S.cancel(sum(u*x for u,x in zip(b,phi(t)))-1/Q(fact(t)))==0
    C={}
    for n in range(1,8):
        C[n]=[]
        for t in level[n]:
            f=rho(t)
            assert f.eval(0)==f.eval(1)==0
            if n<=4:
                assert not f
            if n<=6:
                assert S.cancel(sum(f.nth(j)/Q(j+1)for j in range(n)))==0
            if n<=5:
                assert S.cancel(sum(f.nth(j)/Q(j+2)for j in range(n)))==0
            if n==5:
                assert f==S.Poly(Q(n,fact(t))*K,X)
            if n>=5 and all(size(u)<=4 for u in t):
                C[n].append([f.nth(j)for j in range(7)])
    assert [len(C[n])for n in (5,6,7)]==[9,11,19]
    A6,A7=(S.Matrix(C[n])for n in (6,7))
    assert S.cancel(A6[[0,3],[1,2]].det()+Q(1,27))==0
    d0=S.factor(A7[[0,2,6],[1,2,3]].det())
    d1=S.factor(A7[[0,3,5],[1,2,3]].det())
    assert S.cancel(d0-(9*alpha-4)/11664)==0
    assert S.cancel(d1-(18*alpha**2-5)/14580)==0
    assert S.gcd(d0,d1)==1
    # Degree/endpoint/mean constraints prove upper dimensions. Check the bases
    # used in the theorem including their intersection and the full sum.
    B5=S.Matrix([[S.Poly(K,X).nth(j)for j in range(7)]])
    B6=S.Matrix([[S.Poly(v,X).nth(j)for j in range(7)]for v in (
        z3,X*X*(X-1)*(X*X+X-1))])
    B7=S.Matrix([[S.Poly(v,X).nth(j)for j in range(7)]for v in (
        X**6-X,X*(X-1),z3)])
    assert [B.rank()for B in (B5,B6,B7)]==[1,2,3]
    assert S.Matrix.vstack(B6,B7).rank()==4
    assert S.Matrix.vstack(B5,B6,B7).rank()==5
    print("True rooted forward source counts 9/11/19; ranks 1/2/3 uniformly in alpha!=0.")
    print("Size-six unary source also in the zero-mean physical size-six space; common cubic and full B6 sum verified.")

if __name__=="__main__":
    main()
