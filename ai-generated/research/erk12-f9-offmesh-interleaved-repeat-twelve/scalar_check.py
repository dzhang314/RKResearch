"""Independent reconstruction of the live three-by-three cubic mesh."""
from fractions import Fraction as F
from arbnum import Ball as B
from bound import unpack,contract,A_FIXED,ORDER
from model import nd,ev,I,solve,dot
from literal import eq

def run():
    tau,s,t,r,x,*roots=unpack(list(map(B,contract(False))),B)
    a=B(A_FIXED);k=(1+a)/2
    fix=[tau,s*tau,t*tau,r*tau,x*tau,B(0),k,B(1)]
    D1=nd(fix)
    degree=lambda p,j:ev(I([B(0)]*j+p),1)
    Q=[degree(D1,j)for j in range(4)]
    N=[[(f-a)*degree(nd(fix[:i]+fix[i+1:]),j)for j in range(4)]for i,f in enumerate(fix[:5])]
    M=lambda z:s*t+(s*t-2*s-t*t+t)*z
    dz=lambda z:(2*s-t)*z*z*(z-t)/(2*M(z))
    sdef=s*(2*s-t)/(2*(t-2))
    C1=[(v*sdef+u/2)/(s-1)for u,v in zip(*N[:2],strict=True)]
    R=[-v/2+(r-1)*z-w*dz(r)for v,z,w in zip(N[0],C1,N[3],strict=True)]
    X=[-v/2+(x-1)*z-w*dz(x)for v,z,w in zip(N[0],C1,N[4],strict=True)]
    L=[Q,R,X]
    piv=sum(L[0][i]*(L[1][(i+1)%3]*L[2][(i+2)%3]-L[1][(i+2)%3]*L[2][(i+1)%3])
                    for i in range(3))
    assert abs(piv)>B(F(1,10**20))
    c=solve([z[:3]for z in L],[-z[3]for z in L])
    q=nd(roots)
    for v,w in zip(c,q[:3],strict=True):eq(v,w)
    assert B(0)<roots[0]<roots[1]<roots[2]<B(1)
    for j in range(3):
        df=q[1]+roots[j]*(2*q[2]+3*roots[j])
        assert abs(df)>B(F(1,10))
    assert ORDER==(0,1,3,2)
    print('Independent scalar 3×3 regime: determinant uniformly live, all three literal roots simple and reconstruct the cubic')
if __name__=='__main__':run()
