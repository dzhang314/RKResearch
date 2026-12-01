"""Check the delayed common-cubic i=9 and i=10 finite gates."""
from math import isqrt,prod
from itertools import permutations
import sys
from flint import fmpz_mod_poly_ctx
D=[-1,20,-120,300,-330,132]

def audit(q):
    assert not any(q%i==0 for i in range(2,isqrt(q)+1))
    roots=[r for r in range(q) if sum(c*pow(r,i,q) for i,c in enumerate(D))%q==0]
    assert len(roots)==5
    assert 132%q!=0
    F=fmpz_mod_poly_ctx(q)
    X=F.gen()
    inv=lambda a:pow(int(a)%q,-1,q)
    rows=[]
    for xi,theta in permutations(roots,2):
        guards=[]
        def divide(a,b):
            guards.append(int(b)%q)
            return (int(a)*inv(b))%q
        def j(P,k):
            return sum(int(c)*pow(xi,i+k+1,q)*inv(i+k+1) for i,c in enumerate(P.coeffs()))%q
        P=F(D)/132//((X-xi)*(X-theta))
        assert P*(X-xi)*(X-theta)==F(D)/132
        denom=j(P,1)
        p=divide(j(P,2),denom);t=divide(p,2)
        t3=t**3%q
        Pt,Pp=int(P(t)),int(P(p))
        s0=(1+divide(Pt,t3))%q
        a0=divide(s0*(p-theta)*t3,3*Pp)
        b0=divide(s0*t*t*(t*Pp-(p-theta)*(Pp+t*int(P.derivative()(p)))),3*Pp*Pp)
        L=F([a0-b0*p,b0])
        E=12*P*L-s0*(X-theta)*X*F([20*t*t,-15*t,3])
        E2=E//((X-p)**2)
        assert E2*(X-p)**2==E
        e0,e1,e2=[int(E2[i]) for i in range(3)]
        H9=int(E2(xi))
        H10=(t*(6*a0+8*t*b0)*(5*t*e2+e1)+(a0+t*b0)*(3*e0-20*t*t*e2))%q
        rows.append((xi,theta,p,t,s0,a0,b0,e0,e1,e2,H9,H10,guards))
    assert len(rows)==20
    all_guards=[a for row in rows for a in row[-1]]
    assert len(all_guards)==100
    out=tuple(prod(v)%q for v in (all_guards,[a[10] for a in rows],[a[11] for a in rows]))
    assert all(out)
    print(q,roots,'guard/H9/H10 products',out)
    return out

if __name__=='__main__':
    audit(479 if len(sys.argv)==1 else int(sys.argv[1]))
