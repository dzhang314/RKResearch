"""Literal changed-onset old_e / B5+x / two grade-6 response modes."""
from arith import *
import sympy as S


e=Q(1,2);x=e/2;y=Q(1,3);d=Q(6,7);pole=Q(55,47)
J=list(map(Q,['-1/132','5/33','-10/11','25/11','-5/2','1']))
k=[Q(0)]+J;h=mul(k,[-1,1]);F=[-pole,Q(1)]
K=lambda z:ev(k,z)/ev(F,z)
H=lambda z:ev(h,z)/ev(F,z)


def solve(D,b,r):
    w,pv=exact_solve(list(D.values()),b,r)
    assert all(pv) and all(dot(w,z)==a for z,a in zip(D.values(),b,strict=True))
    return w

def literal():
    A=[[Q(t)*e for t in row.split()]for row in rows]
    B=[Q(t)*e for t in weights.split()]
    assert all(dot(B,v)==e**size(t)/size(t)for t,v in shape(A,T6).items())
    A.append(B);F5=shape(A,T5)
    Ax=solve(F5,[x**size(t)/size(t)for t in F5],8)
    xi=[Q(193,1920),0,Q(81,640),Q(351,640),Q(-2,15),Q(-2,15),Q(-77,1920),Q(1,32)]
    assert Ax==xy(xi,e)
    A.append(Ax); F5=shape(A,T5)
    for j in range(1,6):solve(F5,[Q(1,j)if size(t)==j else Q(0)for t in F5],9)
    RR=shape(A,T6);M=S.Matrix(list(RR.values()));Z=S.symbols('z')
    L=M.T.nullspace();PS=S.Matrix([Z**size(t)/size(t)for t in RR])
    z=[S.Poly((v.T*PS)[0],Z)for v in L]
    R=Z**2*(Z-S.Rational(e))**2
    B=[S.Poly(t,Z)for t in [R,Z*(Z-S.Rational(e))*R]]
    C=lambda z:S.Matrix([[p.nth(j)for j in range(7)]for p in z])
    assert M.rank()==9 and C(z).rank()==2 and C(z+B).rank()==2
    A.append(solve(F5,[y**size(t)/size(t)for t in F5],9));F6=shape(A,T6)
    assert all(K(t)for t in [x,y,d])
    def Lp(t):
        m=size(t);a=(x**m/m-dot(A[8],F6[t][:8]))/K(x)
        b=(y**m/m-dot(A[9],F6[t][:9]))/K(y)
        g=(b-a)/(y-x)
        return [a-g*x,g]
    D={t:Lp(t)for t in F6}
    R0=nod([Q(0),Q(0),e,e]);R1=mul(R0,[Q(0),-e,1]);
    P=add(xy(R0,ev(deriv(R1),y)),xy(R1,-ev(deriv(R0),y)))
    assert ev(deriv(P),d) and ev(deriv(P),y)==0
    ax=ev(P,x)/K(x);ay=ev(P,y)/K(y)
    assert ev(P,d)==K(d)*(ax*(y-d)+ay*(d-x))/(y-x)
    def target(t,z):return z**size(t)/size(t)-K(z)*ev(D[t],z)
    A.append(solve(F6,[target(t,d)for t in F6],10));F6=shape(A,T6)
    _,piv=exact_solve(list(F6.values()),[Q(0)]*len(F6),11)
    assert all(piv)
    vals=[(t,D[t]) for t in D if size(t)==6];assert any(u[0]*v[1]!=u[1]*v[0]for _,u in vals for _,v in vals)
    assert all(not any(u)for t,u in D.items() if size(t)<=5)
    for j,q in enumerate([e,x,y,d],7):
        assert all(dot(A[j],F6[t][:j])==target(t,q)for t in F6)
    print('Literal rational V5 rank9 with half-clock B5; true nominal V6 null dimension2; two independent size-six modes.')
    print('Real rational first11 V6 rank11, truthful preceding x/y, and exact d ingress',e,x,y,d,pole,flush=True)
    return A,D

if __name__=='__main__':literal()
