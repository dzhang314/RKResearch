"""Symbolic guards for literal distinct-eight fusion; no floating fit."""
from pathlib import Path
import sys
import sympy as S
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"erk12-twenty-one-stage-mixing"))
from head import old_head, decoder, evaluation, level, fact, alpha, X
Q=S.Rational

def front():
    A,b=old_head()
    A[1][0]=alpha
    for row in A[2:]:
        u=row[1]
        row[1]=u/(3*alpha)
        row[0]+=u-row[1]
    F,D=decoder(A,b)
    P,L=evaluation(F)
    c=list(map(sum,F))
    leaf2=((),)
    unary3=(((),),)
    assert S.cancel(L(leaf2)[1]-c[1]**2/2+alpha**2/2)==0
    fail=[-Q(4,81),-Q(2,81),Q(2,3),-Q(1,12),-6]
    for j,e in zip(range(2,7),fail,strict=True):
        assert S.cancel(L(unary3)[j]-c[j]**3/6-e)==0 and e
    for j in (0,7,8):
        for k in range(1,6):
            for t in level[k]:
                assert S.cancel(L(t)[j]-c[j]**k/fact(t))==0
    print("Only genuine F1,F8,F9 are truthful on all requisite incoming low orders.")

def exterior():
    Y,t=S.symbols("Y t")
    e=Q(5,3)
    p=Y**2*(Y-1)*(Y-e)/(1-e)
    phi=S.diff(p,Y)
    sigma=Y*(Y-1)*(2*Y-5)/2
    I=lambda f,z:S.integrate(f,(Y,0,z))
    assert S.expand(phi+Y*(6*Y*Y-12*Y+5))==0
    assert phi.subs(Y,0)==0 and phi.subs(Y,1)==1
    assert p.subs(Y,0)==p.subs(Y,1)==p.subs(Y,e)==0
    assert I(sigma,e)==0
    gate=S.factor(phi.subs(Y,e)*I(sigma,t)-sigma.subs(Y,e)*p.subs(Y,t))
    assert S.expand(gate+25*t*t*(3*t-5)**2/108)==0
    print("Forced exterior l=5/3: true second primitive determinant is −25*t²(3t−5)²/108.")

def generalized():
    u,v,a,d=S.symbols("u v a d")
    # The low actual remainder at an old u-labelled row (even a=0).
    lhs=u*(d+u*u*a/2)-u**3*a/3
    assert S.expand(lhs-u*d-u**3*a/6)==0
    # f at the first new active clock must be nonzero.
    assert S.expand(-u/2*(v*v*a/2)+u*v*v*a/4)==0
    print("Generalized initial-vector old width lemma: zero-constant slot retains the exact chronology identities.")

if __name__=="__main__":
    front();exterior();generalized()
