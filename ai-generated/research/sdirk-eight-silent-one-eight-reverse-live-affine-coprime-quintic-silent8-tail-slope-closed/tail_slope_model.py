"""No early quartic contacts, actual silent8 and initial paid tail slope."""
from flint import fmpq as Q, fmpq_poly as P, fmpq_mpoly_ctx, fmpq_mat
from functools import lru_cache
from time import monotonic

C=fmpq_mpoly_ctx.get(('t','u','gamma','r','s'),ordering='lex')
t,u,g,r,s=C.gens(); one=C.constant(1); zero=C.constant(0)
L3=(-Q(1,20),Q(3,5),-Q(3,2),1)
L4=(Q(1,70),-Q(2,7),Q(9,7),-2,1)
TM=t*t-Q(1,2); UM=u**3-4*u*u-u+2
def red(A):
    return (A%TM)%UM if not isinstance(A,(int,Q)) else C.constant(A)
def ev(co,X):
    p=zero
    for a in reversed(co):p=p*X+a
    return red(p)
def coeff(A,i,j):
    return C.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in A.to_dict().items() if e[i]==j})
def at(A,i,X):
    y=zero
    for j in range(A.degrees()[i],-1,-1):y=red(y*X+coeff(A,i,j))
    return y
def inv_constant(A):
    assert A.degrees()[2:]==(0,0,0)
    idx=[(i,j,0,0,0) for i in range(2) for j in range(3)]
    cols=[red(A*C.from_dict({i:1})).to_dict() for i in idx]
    vals=fmpq_mat([[z.get(i,0) for z in cols] for i in idx]).solve(fmpq_mat([[int(i==0)] for i in range(6)]))
    z=C.from_dict({i:vals[j,0] for j,i in enumerate(idx) if vals[j,0]})
    assert red(z*A)==1
    return z
def quo(A,B,i):
    v=B.degrees()[i]
    assert coeff(B,i,v)==1
    Q=zero
    while A and A.degrees()[i]>=v:
        k=A.degrees()[i]
        z=coeff(A,i,k)*C.gens()[i]**(k-v)
        Q+=z;A=red(A-z*B)
    assert not A
    return Q

@lru_cache(None)
def model(front):
    A,B,m=map(red,(2+2*t,2-2*t,zero) if front=='star' else (2+2*t,3+4*t,(1+6*t)/2))
    ha,hb=map(red,((A-1)/2,(B-1-m)/2))
    a,b=g*A,g*B
    la,lb=ev(L4,a),ev(L4,b)
    l3a,l3b=ev(L3,a),ev(L3,b)
    L3X,L4X=ev(L3,s),ev(L4,s)
    Delta=red((b-a)*la*lb)
    H4=ev([red(v*inv_constant(red(-Q(4,3)+2*(A+B)-2*A*B))) for v in
           (A*B,-A-B-A*B,1+(A+B)/2,-Q(1,3))],s)
    S=red(L4X*((b-s)*lb*(a-r)*ha+(s-a)*la*(b-r)*hb))
    J=red(Delta*L3X-L4X*((b-s)*lb*l3a+(s-a)*la*l3b))
    for x,h in ((a,ha),(b,hb)):
        assert at(S,4,x)==red(Delta*(x-r)*h) and not at(J,4,x)
    x=1-g;c=red(x-g*u)
    k=red(1+2*u-u*u)
    Jx,Jc=[at(J,4,q) for q in (x,c)]
    Sx,Sc=[at(S,4,q) for q in (x,c)]
    A0=red(2*(x-r)*Jc-k*(c-r)*Jx)
    B0=red(2*(x-r)*Sc-k*(c-r)*Sx)
    assert [v.degrees()[3] for v in (A0,B0)]==[1,2]
    a0,a1=[coeff(A0,3,i) for i in range(2)]
    b0,b1,b2=[coeff(B0,3,i) for i in range(3)]
    R=red(a1*a1*b0-a0*a1*b1+a0*a0*b2)
    q=(s-A)*(s-B)
    Q0=quo(red(at(S,4,g*s)-Delta*(g*s-r)*H4),red(q),4)
    Q1=quo(at(J,4,g*s),red(q),4)
    return R,(a0,a1,b0,b1,b2),(A0,B0,Jx,Jc),(S,J,Q0,Q1),(A,B,a,b,ha,hb,m,Delta,H4,x,c,k,la,lb)

if __name__=='__main__':
    for fs in ('star','arithmetic'):
        R,co,tail,v,gs=model(fs)
        print(fs,'C/E and R degrees',[a.degrees() for a in tail],R.degrees(),flush=True)
