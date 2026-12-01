"""Exact horizon factor and low source polynomials from original clock taps."""
from sympy import QQ
from sympy.polys.fields import field

def read(a,b,c,u):
    da=-a*a/2
    db=u*a-b*b/2
    E=2*a/3+(c-a)*((u*a*a-b**3/3)/db-2*a/3)/(b-a)
    H=(c-a)*(u*da/db)/(b-a)
    U1,U2=a*a-E*a,b*b-E*b
    V1,V2=da-H*a,db-H*b
    w,z=c**3/3-E*c*c/2,-H*c*c/2
    det=U1*V2-U2*V1
    la,lb=(w*V2-U2*z)/det,(U1*z-w*V1)/det
    dc=a*la+b*lb-c*c/2
    M=lambda j:sum(v**j/(d*(v-w)*(v-z)) for v,w,z,d in
                   [(a,b,c,da),(b,a,c,db),(c,a,b,dc)])
    return dc,M

def verify():
    K,a,b,c,u,h=field('a,b,c,u,h',QQ)
    d,M=read(a,b,c,u)
    T=3*a*a*u-a*b*c-2*a*c*u+b*b*c
    A=a*b+2*a*u-b*b
    B=3*a*a*c*u+a*a*h*u-a*b*c*h-2*a*c*h*u+b*b*c*h
    factor=-4*A/(3*a*c*(a-b)*(2*a*u-b*b)*T)
    assert M(2)-2*h*M(1)/3==factor*B
    assert -2*M(1)/3==factor*(a*a*u-a*b*c-2*a*c*u+b*b*c)
    K,a,b,c,h=field('a,b,c,h',QQ)
    u=b*c*h*(a-b)/(a*(3*a*c+a*h-2*c*h))
    d,M=read(a,b,c,u)
    assert M(1)==-6*(3*c+h)/(a*(3*c-2*h)*(3*b*c+b*h-2*c*h))
    assert M(2)==2*h*M(1)/3
    xi=(h*M(2)-M(3))/(h*M(1)-M(2))
    assert xi==2*h*h/(3*c+h)
    print('exact original row-four solve and horizon gate factor verified')
    print('original nonzero moment and synthetic monic-cubic root formulas verified')
if __name__=='__main__':
    verify()
