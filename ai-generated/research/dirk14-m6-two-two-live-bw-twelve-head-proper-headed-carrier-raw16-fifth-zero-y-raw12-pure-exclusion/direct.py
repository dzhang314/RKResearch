"""Literal triangular controls, using the independent Python rational-function backend."""
from os import environ
environ["SYMPY_GROUND_TYPES"]="python"
import sympy as s
from sympy.polys.rings import ring
from sympy.polys.fields import field
from common import report

def main():
    K,x,w=field("x w",s.QQ)
    Q,Z=ring("Z",K)
    g=Q.ground_new
    def I(p):
        return Q.from_dict({(j+1,):a/(j+1) for (j,),a in p.items()})
    def ev(p,z):
        return p.evaluate(Z,z)
    def interp(values,nodes,t):
        ans=K.zero
        for j,(a,n) in enumerate(zip(values,nodes)):
            h=a
            for i,q in enumerate(nodes):
                if i!=j:
                    h*=(t-q)/(n-q)
            ans+=h
        return ans
    q=x*x-4*x+1
    y=-x*(x+1)/q
    m=(x-2)*(2*x-1)
    k=6*(x-1)**2/(5*m)
    p0=-x*(x+1)/(5*m)
    a0=p0-y
    mu=q/(10*m)
    u=(y+(1+w)*a0)/(1-(1+w)*(k+mu/w))
    v=u+w*(u-y)
    delta=w*(u-y)/(1+w)
    ax=a0+k*x
    p3=Z*(Z-1)*(Z-g(x))
    p4=p3*(Z-g(y))
    p5=p4*(Z-g(u))
    L=I(p3)
    J5=I(p5)
    N=w*ev(p4,u)-ev(L,u)
    D=u-y-a0-k*v
    S3=mu*v*ev(p4,v)/D
    vals=(y,u,v,x)
    pv=tuple(ev(p3,z) for z in vals[:3])
    cv=(K.one,y,u)
    chi=interp([-ev(J5,z)/b for z,b in zip(cv,(-ev(L,K.one),-ev(L,y),N))],cv,x)
    Jx=ev(J5,x)/ev(L,x)
    def local(g5):
        c=g5/((v-u)*(v-y))
        b=(ax-(v-y)*c)/(u-y)
        a=1-b-c
        T=[[0,0,0,0],
           [(w*ev(p4,u)-delta*pv[1])/pv[0],delta,0,0],
           [0,S3/pv[1],0,0],
           [a/pv[0],b/pv[1],c/pv[2],0]]
        def mv(M,p):
            return [sum(c*u for c,u in zip(r,p)) for r in M]
        def C(f):
            p=[ev(f,z) for z in vals[:3]]+[K.zero]
            A=mv(T,p)
            B=mv(T,[a*b for a,b in zip(vals,p)])
            D=mv(T,A)
            return vals[3]*A[3]-B[3]-D[3]
        eta=C(p3)
        T[3][3]=eta
        assert C(p3)==0
        assert C(p5)==(x-v-eta)*g5
        return eta,C(p4)
    e0,k0=local(K.zero)
    e1,k1=local(K.one)
    e=e1-e0
    k=k1-k0
    c=delta**2*u*(u-x)*(x-1)*(x-y)/N
    h=e0+v-x
    # Expand the determinant independently after the literal matrix reads.
    p=((k0*e-k*h)*(Jx-chi)+c*(h+e*Jx)).numer
    X,W=x.numer,w.numer
    A=p*X**2*(X+1)**2*(W+1)**2
    B=(X-1)**4*(u-x).numer*(u-y).numer**2*(v-x).numer**2
    assert A and B and A.exquo(B).degrees()==(0,0)
    report(p.degrees())

if __name__=="__main__":
    main()
