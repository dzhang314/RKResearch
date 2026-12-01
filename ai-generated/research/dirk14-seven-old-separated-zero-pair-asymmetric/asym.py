"""Explicit even nodal deformation and genuine nonsymmetric causal functionals."""
from pathlib import Path
from functools import reduce
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-radius-cofactor'))
from cofactor import PolyOps

ECOEF=((2,-2,3,1,21),(3,-5,11,10,231),(4,-140,429,5,143))

def even_direction(k,coeff=(1,0,0)):
    Z,O=k.Z,k.O
    E=[Z]*9
    for (j,a,b,c,d),w in zip(ECOEF,coeff):
        E[0]+=O*c*w/d
        E[2]+=O*a*w/b
        E[2*j]+=O*w
    return E

def shape(a,b,c,s,Z,O,nz,coeff=(1,0,0)):
    K=PolyOps(Z,O,nz)
    im=lambda p:sum((u/(2*i+1)for i,u in enumerate(p)),Z)
    F=K.pro([[Z,O],[-O,O],[-a,O],[-b,O],[-c,O]])
    delta=im([Z]+F)/K.check(im(F))
    H=K.pro([[Z,O],*[[ -z,Z,O]for z in (a,b,c,delta)]])
    H=K.add(H,K.scale(even_direction(K,coeff),s))
    return K,H,delta

def data(K,H,ordinary):
    Z,O=K.Z,K.O
    assert len(ordinary)==9
    u1,u2,u3=ordinary[:3]
    P6=K.pro([[-x,O]for x in ordinary[3:]])
    base=K.pro([[-O,Z,O],[-u1,O],[-u2,O],[-u3,O]])
    dd=K.mom(K.mul(P6,K.vint(base)))
    u=K.mom(K.mul(P6,K.vint([Z]+base)))/K.check(dd)
    p=K.mul(P6,[-u3,O])
    hull=K.mul(H,[-O,Z,O])
    kap=[K.mom(hull[i+1:])for i in range(11)]
    q=K.pro([[-O,Z,O],[-u,O],[-u1,O],[-u2,O]])
    qs=(K.vint(q),K.vint([Z]+q))
    ψ=[[K.mom(K.mul(Q,p[i+1:]))for i in range(7)]for Q in qs]
    derivative=lambda p:[i*v for i,v in enumerate(p)if i]
    Dp=derivative(p)
    kappa=lambda x:K.val(kap,x)
    denom=[K.check((x-u)*kappa(x)*K.val(Dp,x))for x in ordinary[2:]]
    def vec(z):
        return [sum((K.val(z,x)*K.val(f,x)/d for x,d in zip(ordinary[2:],denom)),Z)for f in ψ]
    M=[vec([Z]*i+[O])for i in range(4)]
    det=lambda a,b:a[0]*b[1]-a[1]*b[0]
    R=[det(M[1],M[2]),-det(M[0],M[2]),det(M[0],M[1])]
    return u,dd,M,R,kappa,hull

def genuine(K,H,ordinary):
    Z,O=K.Z,K.O
    u,dd,M,R,ka,Hu=data(K,H,ordinary)
    shifts=[sum((R[i]*M[i+1][j]for i in range(3)),Z)for j in range(2)]
    x=(O+u)/2
    Y,Z1=ordinary[-1],ordinary[-2]
    y,z=(O+Y)/2,(O+Z1)/2
    val=lambda V,U:K.val(V,U)
    C=K.check
    hminus=x*x*y*y*ka(Y)/2
    amp=hminus/C(val(R,Y))
    lam=2*(3*x-y)*(x-y)/C(3*x*x)
    hz=x*x*z*z*(3*y-z)/C(12*(x-y)*(y/3-z))
    hplus=hz*(Z1-u)*ka(Z1)
    contact=amp*val(R,Z1)-hplus
    cub=lambda a,b,c:K.pro([[-f,O]for f in (a,b,c)])
    J=lambda p,x:K.val([Z]+[v/(i+1)for i,v in enumerate(p)],x)
    rho_y=(x-y)*(2*x*x+2*x*y-y*y)/C(x*x)
    rho_z=(x+y+z)*lam-J(cub(x,y,z),z)/C(hz)
    t=(rho_z-rho_y)/C(Z1-Y)
    s=rho_y-t*Y
    V=ordinary[-3]
    v=(O+V)/2
    p=cub(v,y,z)
    hv=amp*val(R,V)/C((V-u)*ka(V))
    d3=(s+t*V-(v+y+z)*lam-2*val(p,x)/C(x*x))*hv+J(p,v)
    return [*shifts,contact,d3],(u,dd,amp,R,ka,Hu,hz,hv)
