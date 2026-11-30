"""Exact first V7 weighted ordinary-output gate with a physical terminal 1."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'erk12-off-one-earlier-rational-square'))
from square_certify import *

def data(P):
    x,y,e,d0,d1,h,F=[P[k]for k in ('x','y','e','b','d1','h','F')]
    z,o=I(0),I(1)
    Z=nod([z,x,y,e,d0,d1]);rr=P['rr'];J=nod(rr)
    W=[sum(h[i+j+1]/(j+1)for j in range(len(h)-1-i))for i in range(len(h)-1)]
    a=[(1-v)*ev(W,v)*ev(Z,v)/(ev(deriv(h),v)*ev(F,v))for v in rr]
    assert all(v.sign()for v in a)
    M=[sum(w*t**i for w,t in zip(a,rr,strict=True))for i in range(7)]
    D=I(DZ)
    mm=[[M[i+j]-(D if i==j==3 else z)for j in range(4)]for i in range(4)]
    B3=sum(1/(w*ev(deriv(J),r)**2)for w,r in zip(a,rr,strict=True))
    guard=1-D*B3
    assert guard.sign()
    cl=[];ranks=[]
    for k in range(3):
        b=[]
        for j in range(4):
            T=lambda x:(1-x)*sum((v+1)*x**v for v in range(j+1))/((j+1)*(j+2))
            rhs=sum(w*t**k*T(t)for w,t in zip(a,rr,strict=True))+(D/5 if j==3 and k==2 else z)
            b.append(rhs)
        K,pp=solve_rect(mm,b,4)
        assert K[-1].sign()
        cl.append(K);ranks.extend(pp)
    print('Live weighted moment determinant guard 1−δ B3:',guard.show(),flush=True)
    for ii in range(1,3):
        for jj in range(ii):
            f,g=cl[ii],cl[jj]
            mat=[[z]*k+f+[z]*(2-k)for k in range(3)]+[[z]*k+g+[z]*(2-k)for k in range(3)]
            try:
                _,pd=solve_rect(mat,[z]*6,6)
            except AssertionError:continue
            val=prod(pd,start=o)
            assert val.sign()
            if val.sign()<0:val=-val
            print('Independent actual first-clock cubics',jj,ii,'absolute Sylvester determinant',val.show(),flush=True)
            print('This fixed early spectrum still has no strict first weighted high receiver; arbitrary later mesh.',flush=True)
            return
    raise AssertionError('No separated first-clock resultant')
if __name__=='__main__':
    P=verify()
    data(P)
