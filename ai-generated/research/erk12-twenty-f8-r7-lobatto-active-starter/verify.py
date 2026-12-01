"""Symbolic and real-Lobatto guard replay for the active old starter branch."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk12-twenty-two-real-lobatto'))
from build22 import K,H,J,Z,O,ev,intp,nodal
import sympy as S
Q=S.Rational

def exact_words():
    a,u,z,w=S.symbols('a u z w')
    co=lambda n:S.Matrix([[v**n for v in (S.Integer(0),a,Q(1,2),S.Integer(1),S.Integer(1))]])
    D=S.Matrix([[0,-a*a/2,0,0,0]])
    F=S.Matrix([[0,0,-a/16,a/4,0]])
    gamma=2/(3*a)-2
    beta=lambda v:-(v+4*a*a-1)/(2*a)
    def matrix(v):
        return S.Matrix.vstack(co(0),co(1),co(2)-gamma*D,F+(v-Q(1,2))*D,co(3)-beta(v)*D)
    def rhs(v,dv):
        return S.Matrix([v,v*v/2+dv,v**3/3+(2*a/3)*dv,0,v**4/4+(a*a/2)*dv])
    def simp(A):
        return A.applyfunc(S.factor)
    M=matrix(u)
    assert S.factor(M.det()+a*a*(u-1)/64)==0
    A6=simp(matrix(a).inv()*rhs(a,z))
    f6=S.factor((D*A6)[0])
    vste=S.Matrix([1,a,a*a-gamma*z,f6+(u-Q(1,2))*z,a**3-beta(u)*z])
    A7=simp(M.inv()*(rhs(u,0)-w*vste))
    f7=S.factor((D*A7)[0]+w*z)
    assert S.factor(f6-a*(a-1)*(z+a*a/2))==0
    assert S.factor(f7.subs(w,0)-a*u*u*(u-1)/2)==0
    A=[[],[a],[Q(1,2)-1/(8*a),1/(8*a)],[-1+1/(2*a),-1/(2*a),2],
       [Q(1,6),0,Q(2,3),Q(1,6)],list(A6),list(A7)+[w]]
    c=S.Matrix(list(map(S.sympify,[0,a,Q(1,2),1,1,a,u])))
    with_power=lambda k:c.applyfunc(lambda v:v**k)
    C=S.diag(*c)
    act=lambda g:S.Matrix([S.factor(sum(p*q for p,q in zip(row,g)))for row in A])
    d=simp(act(c)-with_power(2)/2)
    f=act(d)
    eq=lambda x,y:simp(x-y)==S.zeros(x.rows,x.cols)
    assert eq(act(S.ones(7,1)),c)
    assert eq(d,S.Matrix([0,-a*a/2,0,0,0,z,0]))
    assert eq(f,S.Matrix([0,0,-a/16,a/4,0,f6,f7]))
    assert eq(act(with_power(2))-with_power(3)/3,(2*a/3)*d+gamma*f)
    assert eq(act(f)+(C-Q(1,2)*S.eye(7))*f,S.zeros(7,1))
    V=act(with_power(3))-with_power(4)/4-(a*a/2)*d+(C+(4*a*a-1)*S.eye(7))*f/(2*a)
    assert eq(V,S.zeros(7,1))
    W5=act(C*f)
    H5=act(with_power(4))-with_power(5)/5
    known=S.Matrix.hstack(d,f,C*f,W5)
    cert=S.Matrix([2*a**3/5,-2*(5*a**3-1)/(5*a),-3/(5*a),2/(5*a)])
    R5=simp(H5-known*cert)
    G5=(C-Q(1,2)*S.eye(7))*(C-S.eye(7))*f
    assert R5[:5,0]==S.zeros(5,1) and G5[:5,0]==S.zeros(5,1)
    gate=G5[5]*R5[6]-G5[6]*R5[5]
    target=-w*(u-a)*(a-1)**3*(2*a-1)**2*(a*a+2*z)**2/10
    assert S.factor(gate-target)==0
    b0,b1,b2=S.symbols('b0 b1 b2')
    first=Q(1,2)*(a/16)*b0+(a-1)*(a*a/2)*b1*f6/(z+a*a/2)+(u-1)*b2*f7.subs(w,0)
    M0=Q(1,2)
    target=a/2*(b0*M0*M0*(M0-1)**2+b1*a*a*(a-1)**2+b2*u*u*(u-1)**2)
    assert S.factor(first-target)==0
    print('actual fifth reserve tail minor:',S.factor(gate))
    print('actual first (C−1)f read: (a/2) times primitive of Y²(Y−1)²')

def lobatto():
    ys=[Z,(O-J/33)/2,(O-H/33)/2,K(1,2),(O+H/33)/2,(O+J/33)/2,O]
    assert len(set(ys))==7
    four=six=0
    for ia in (1,2,4,5):
        a=ys[ia]
        n=nodal([Z,a,K(1,2),O])
        for l in ys[1:6]:
            assert ev(intp(n),l)
            four+=1
        for iu in (1,2,4,5):
            if ia==iu:continue
            u=ys[iu]
            for l in ys[1:6]:
                na,nu=nodal([Z,K(1,2),O,u]),nodal([Z,a,K(1,2),O])
                wa=ev(intp(na),l)/ev(na,a)
                wu=ev(intp(nu),l)/ev(nu,u)
                assert wa and wu
                six+=1
    assert (four,six)==(20,60)
    print('exact guarded Lobatto labels: 20 four-site primitives, 60 live a/u cardinal pairs')
    print('PASS: active repeated-starter scope')

if __name__=='__main__':
    exact_words()
    lobatto()
