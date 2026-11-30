"""Exact polynomial and literal low-profile audits for the off-one lock."""
from pathlib import Path
import sys
import sympy as s

def identity():
    m=s.symbols("m0:5")
    k,d=s.symbols("k d")
    a=m[2]-m[0]
    delta=m[2]**2-m[1]*m[3]
    ss=m[2]*m[3]-m[1]*m[4]
    vv=m[3]**2-m[2]*m[4]
    t=2*m[4]-m[2]-m[0]
    rec=[(k+5+i)*m[i+2]-(i+4)*d*m[i+1]-(k+1+i)*m[i]+(i*d*m[i-1] if i else 0)
         for i in range(3)]
    goal=(k+1)**2*((3*a*vv+delta*t)**2-3*a*ss*ss*t)-144*ss*ss*(delta*d*d-ss*d+vv)
    B=s.groebner(rec,*reversed(m),k,d,order="grevlex")
    assert B.reduce(s.expand(goal))[1]==0
    print("Cleared three-recurrence collision identity: exact, no k divisions")

def half():
    x,d=s.symbols("x d")
    e=s.Rational(1,2)
    r=x*(x-e)
    J=(x-1)*(x**4-2*x**3+s.Rational(14,11)*x**2-s.Rational(3,11)*x+s.Rational(1,66))
    H=r*J
    assert all(s.integrate(H*x**j,(x,0,1))==0 for j in range(5))
    assert s.Matrix(5,5,lambda i,j:1/s.S(i+j+3)-e/s.S(i+j+2)).det()
    W=sum(x**i*sum(s.expand(H).coeff(x,i+j+1)/s.S(j+1)for j in range(7-i))for i in range(7))
    assert s.gcd(W,H)==1 and s.gcd(H,s.diff(H,x))==1
    assert len(s.Poly(J,x).intervals())==5
    mu=r*(x-d)*s.diff(J,x)*(x-e/2)
    m=[s.factor(s.integrate(mu*x**j,(x,0,1)))for j in range(4)]
    assert m[2]==e*m[1] and m[3]==e*m[2]
    D=s.factor(m[1]**2-m[0]*m[2])
    assert D==-d*(2*d-1)/1229437440
    print("Exact half-scale determinant:",D)

def original_old_alias():
    base=Path(__file__).resolve().parent.parent/'erk12-beta-single-b6-rank-one-residue-ten'
    sys.path.insert(0,str(base))
    from rankone import rows,weights,H,T5,T6,Q,C,tree,solve,size,eq
    X=s.Symbol("X")
    B=[[C(Q(q))for q in row.split()]for row in rows]
    old=[C(Q(q))for q in weights.split()]
    original=tree(B,T6,H)
    assert all(eq(old,v)==C(Q(1,size(t)))for t,v in original.items())
    clocks=list(map(sum,B))
    assert any(old[i] and old[j] and clocks[i]!=clocks[j]for i in range(1,7)for j in range(1,i))
    assert s.Matrix(list(original.values())).rank()==7
    B.append(old)
    Fs=tree(B,T5,H)
    B.append(solve(list(Fs.values()),[C(Q(1,2)**size(t)/size(t))for t in T5],H))
    G=tree(B,T6,H)
    M=s.Matrix(list(G.values())).T
    P=s.Matrix(6,len(T6),lambda i,j:int(size(T6[j])==i+1))
    assert M.rank()==9 and M.col_join(P).rank()==11
    modes=(P*s.Matrix.hstack(*M.nullspace())).columnspace()
    d1=s.diff(X**2*(X-1)**2,X)
    d2=s.diff(X**3*(X-1)**3,X)
    cand=[s.Matrix([v.expand().coeff(X,i)for i in range(6)])for v in (d1,d2)]
    assert len(modes)==2 and s.Matrix.hstack(*modes,*cand).rank()==2
    print("Actual old B6 and normalized old/x nominal alias plane: exact")

if __name__=='__main__':
    identity()
    half()
    original_old_alias()
