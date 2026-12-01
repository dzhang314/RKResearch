"""Exact outward original late determinant on the guarded moving one-endpoint fibre."""
from pathlib import Path
import sys
from itertools import permutations
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk12-twenty-moving-one-endpoint-jacobi-ingress'))
from scalar import A,B,I,J5,J6,Q,R,ev,ip,mul,deriv,int1,int2,verify
def run():
    ys=[I(0)]+verify()
    xs=[1-y for y in ys]
    alpha=I(A,B)
    g=[ev(J5,y)for y in ys]
    mu=F(1,2561328)
    lamrho=mu/(ys[3]*g[3]*(ev(deriv(J6),ys[3])+alpha*ev(deriv(J5),ys[3])))
    T=mu*(-J5[0]/Q(I(0),alpha)+sum(J5)/Q(I(1),alpha))
    M=-mu/Q(I(0),alpha)
    k=lamrho*(R(ys[3])-R(ys[6])*int1(ys[3],ys[3])/int1(ys[6],ys[3]))
    assert k.sign() and (T-k*g[3]).sign()
    assert T.l>0 and M.u<0
    bounds=[];fail=[]
    for tail in permutations((1,2,3,5)):
        q,p,s=tail[-3:]
        pp=[I(1)]
        for x in (I(0),I(1),xs[p],xs[s]):
            pp=mul(pp,[-x,I(1)])
        actual=[]
        for h in (pp,[I(0)]+pp):
            H1=ev(ip(h),I(1));Hs=ev(ip(h),xs[s])
            if s==3:
                xi=(k*Hs-M*H1)/(T-k*g[3])
                eta=-Hs-g[3]*xi
            else:
                xi=-Hs/g[s]
                eta=(-M*H1-T*xi)/k
            H=lambda j:ev(ip(h),xs[j])+g[j]*xi+(eta if j==3 else 0)
            actual.append([H(p),H(q)])
        z=actual[0][0]*actual[1][1]-actual[0][1]*actual[1][0]
        print('chronology',(6,4,*tail),'late determinant',z)
        if z.sign():
            bounds.append(min(abs(z.l),abs(z.u)))
        else:
            fail.append(tail)
    print('all nonzero','unless',fail, 'smallest exact absolute bound shown', float(min(bounds)))
    assert len(bounds)==24 and not fail and min(bounds)>F(14,10**8)
    print("PASS: all 24 true late-order determinants absolutely exceed 14/10^8")
    return bounds,fail
if __name__=='__main__':run()
