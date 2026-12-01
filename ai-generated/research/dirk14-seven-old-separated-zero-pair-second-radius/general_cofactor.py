from pathlib import Path
import sys
from functools import reduce
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-radius-cofactor'))
from cofactor import PolyOps

def kernel(a,b,c,delta,u,Z,O,nz):
    k=PolyOps(Z,O,nz)
    p=k.pro([[Z,O],*[[ -y,Z,O]for y in [b,c,delta]]])
    horn=k.pro([[ -O,Z,O],[-a,Z,O],p])
    kap=[k.mom(horn[i+1:]) if i%2==0 else Z for i in range(11)]
    # More directly, coefficient of U^i in the integrated divided difference
    # is I(sum_j horn[i+1+j] V^j). Parity gives an even polynomial.
    assert all(k.mom(horn[i+1:])==Z for i in range(1,11,2))
    Y=(b,c,delta)
    kapY=kap[::2]
    q=k.pro([[-O,Z,O],[-u,O],[-a,Z,O]])
    qs=(k.vint(q),k.vint([Z]+q))
    # Coefficients of the integrated divided difference of the tail hull.
    psi=[[k.mom(k.mul(Q,p[i+1:]))for i in range(7)]for Q in qs]
    cen=k.check(-u*kapY[0]*p[1])
    den=[k.check((w-u*u)*k.val(kapY,w)*2*w*
         reduce(lambda a,b:a*b,(w-y for j,y in enumerate(Y)if j!=i),O))
         for i,w in enumerate(Y)]
    def compat(basis):
        out=[]
        for f in psi:
            w=k.mul(basis,f)
            ev,od=w[::2],w[1::2]
            out.append(w[0]/cen+sum((2*(u*k.val(ev,y)+y*k.val(od,y))/z
                                     for y,z in zip(Y,den)),Z))
        return out

    return k,p,kap,q,qs,psi,compat


def calculation(a,b,c,delta,u,Z,O,sqrt,nz):
    k,p,kap,q,qs,psi,compat=kernel(a,b,c,delta,u,Z,O,nz)
    r=sqrt(delta)
    x=(O+u)/2;y=(O-r)/2;z=(O+r)/2
    kr=k.val(kap[::2],delta)
    hy=x*x*y*y*kr/2
    hz=x*x*z*z*(3*y-z)*(z-x)*kr/(6*k.check(x-y)*k.check(y/3-z))
    alpha=(hy+hz)/2;beta=(hz-hy)/(2*k.check(r))
    A0=compat([alpha,beta])
    A2=compat([-delta,Z,O])
    A3=compat([Z,-delta,Z,O])
    det=lambda a,b:a[0]*b[1]-a[1]*b[0]
    W1=compat([r,O])
    W2=compat([Z,r,O])
    return {
        'rank2':det(W1,W2),
        'aff':A0,'axis':A2,'alpha':alpha,'beta':beta,

        'k':k,'p':p,'kap':kap,'q':q,'psi':psi,'qs':qs,'r':r,
        'ycontact':hy,'zcontact':hz,'compat':compat,
        'numerator':det(A0,A2),'denominator':det(A2,A3),
    }
