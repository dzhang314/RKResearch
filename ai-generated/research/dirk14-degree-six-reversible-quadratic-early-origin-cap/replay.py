"""Exact early-origin fourth and fifth polynomials, including the polar second mark."""
from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring


def model(K,a,b,f,polar):
    R,x=ring("x",K)
    I=K.one
    J=lambda p:R.from_dict({(i+1,):c/(i+1) for (i,),c in p.items()})

    def inv(v,w):
        p,q=w,v
        d,e=R.zero,R.one
        while q:
            z,r=p.div(q)
            p,q=q,r
            d,e=e,d-z*e
        assert p.degree()==0
        return d.quo_ground(p[0,])

    def at(p,t):
        z=K.zero
        for i in range(p.degree(),-1,-1):z=z*t+p.get((i,),K.zero)
        return z

    V=R(a)+b*x+x*x
    F=f*x
    k=f+I/3
    W=(J(V)+F*V).quo_ground(k)
    iv=inv(V,W)
    U=(-J(W)*iv).rem(W)
    R0,rem=(J(W)+V*U).div(W)
    assert not rem
    D,C=16*a-3*b*b,8*a-b*b
    E=F*R0-k*U
    assert E==(f-1)*x*(C*x+2*a*b)/(4*D)
    if polar:
        b0=-J(J(V))
        B=(-b0*iv).rem(W)
        M,rem=(b0+V*B).div(W)
        assert not rem and F==R0 and k*U==F*F
        assert F*M-k*B==x*(C*x+2*a*b)/(3*D)

    w=-2*a*b/C
    theta=-k/at(F,w)
    V4=V+theta*W
    W4=(x-w)*W
    assert at(V4,w)==-2*a*(6*a-b*b)*D/(3*f*C*C)
    A1=-J(J(V4))
    A2=-J(J((x-w)*V))
    iv4=inv(V4,W4)
    B1=(-A1*iv4).rem(W4)
    B2=(-A2*iv4).rem(W4)
    assert not B1.get((0,)) and not B2.get((0,))
    assert A1*B2-A2*B1==-C**3*(3*f+1)*x*x*W4*(x-w)**2/(
        480*a*b*f*(6*a-b*b)*D)


K,a,b,f=field("a b f",QQ)
model(K,a,b,f,False)
print("Exact F=fX origin-first-third closure, with the live fourth height and the squared collision factor.")
Kp,a,b=field("a b",QQ)
model(Kp,a,b,Kp.one,True)
print("Exact original f=1 second-mark condition and specialized fifth repeated factor with no division by 1-f.")
