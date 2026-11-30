"""Necessary true V7 top adjoint on the Radau-square rank envelope."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'erk12-off-one-earlier-rational-square'))
from square_certify import *

def fifth(P):
    x,y,e,d0,d1,F,h=[P[k]for k in ('x','y','e','b','d1','F','h')]
    rr=P['rr'];z,o=I(0),I(1);Z=nod([z,x,y,e,d0,d1]); J=nod(rr)
    W=[sum(h[i+j+1]/(j+1)for j in range(len(h)-1-i))for i in range(len(h)-1)]
    weight=[ev(W,a)/ev(deriv(h),a)for a in rr]
    U=[ev(Z,a)/ev(F,a)for a in rr]
    Q=[u*v for u,v in zip(weight,U,strict=True)]
    qf=[u*ev(deriv(J),a)for a,u in zip(rr,Q,strict=True)]
    L=[z]*4;cs=[]
    for j,a in enumerate(rr):
        L0=nod([v for i,v in enumerate(rr)if i!=j]);L0=xy(L0,1/ev(L0,a));cs.append(L0)
        L=add(L,xy(L0,1/qf[j]))
    V=int0(add(xy(L,-1),xy(J,1/I(DZ))))
    V[0]=-ev(V,o)
    theta=[ev(V,a)*v+a/5 for a,v in zip(rr,qf,strict=True)]
    assert any((a-b).sign()for i,a in enumerate(theta)for b in theta[:i])
    print('Four unequal forced ghost values:',[t.show()for t in theta],flush=True)
    # Independently assemble the actual degree-3 receiving polynomial K for r=0,1,2 test inputs.
    diff=[]
    for j in range(3):
        f=[a**j for a in rr]
        K=[z]*4
        for i,L0 in enumerate(cs):
            v=int0(L0)
            read=sum(w*a0*(ev(v,o)-ev(v,a))for w,a0,a in zip(Q,f,rr,strict=True))/Q[i]
            K=add(K,xy(L0,read))
        kiri=K[3]
        UB=[(1-a**5)/5 for a in rr]
        d1=sum(w*(a**4*ev(K,a)-u*v)for w,a,u,v in zip(Q,rr,UB,f,strict=True))
        d2=I(DZ)*(kiri+(I(QF(1,5))if j==2 else z))
        diff.append(d1+d2)
    assert any(t.sign()for t in diff)
    print('Exact fifth adjoint residuals on true prefix-zero V7 basis 1,X,X²:',[v.show()for v in diff],flush=True)
    print('Thus no first new clock or tail choices can complete the anchored spectrum, even without imposing chronology on K.',flush=True)

if __name__=='__main__':
    P=verify()
    fifth(P)
