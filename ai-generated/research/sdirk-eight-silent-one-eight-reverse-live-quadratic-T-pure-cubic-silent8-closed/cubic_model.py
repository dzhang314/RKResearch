"""Quadratic reverse numerator, pure shifted Legendre cubic, actual silent8."""
from star_model import *

@lru_cache(None)
def setup(front):
    A,B,m=map(red,(2+2*t,2-2*t,zero) if front=='star' else (2+2*t,3+4*t,(1+6*t)/2))
    ha,hb=map(red,((A-1)/2,(B-1-m)/2))
    a,b=g*A,g*B
    x=1-g;c=red(x-g*u);d=red(2*c-x);k=red(1+2*u-u*u)
    H4=ev([red(v*inv_constant(red(-Q(4,3)+2*(A+B)-2*A*B))) for v in
            (A*B,-A-B-A*B,1+(A+B)/2,-Q(1,3))],s)
    S=ev(L3,s)
    E2=red((s-a)*(s-b))
    sa,sb,sc,sx=[at(S,4,v) for v in (a,b,c,x)]
    U=red((b-s)*sa*inv_constant(ha)+(s-a)*sb*inv_constant(hb))
    ea,eb,ec,ex=[at(E2,4,v) for v in (a,b,c,x)]
    assert ea==eb==0
    Ua,Ub,Uc,Ux=[at(U,4,v) for v in (a,b,c,x)]
    assert Ua==red((b-a)*sa*inv_constant(ha)) and Ub==red((b-a)*sb*inv_constant(hb))
    alpha=red(2*sc*ex-k*sx*ec)
    beta=red(2*sc*Ux-k*sx*Uc)
    Z=red(Uc*ex-Ux*ec)
    return (A,B,ha,hb,a,b,c,x,d,k,H4),(S,E2,U,sa,sb,sc,sx), (alpha,beta,Z)

@lru_cache(None)
def regular(front):
    (A,B,ha,hb,a,b,c,x,d,k,H4),(S,E2,U,sa,sb,sc,sx),(alpha,beta,Z)=setup(front)
    T=red(alpha*U-beta*E2)
    assert T.degrees()[4]==2 and coeff(T,4,2)==-beta
    assert at(T,4,x)==red(k*sx*Z) and at(T,4,c)==red(2*sc*Z)
    assert at(T,4,a)==red(alpha*(b-a)*sa*inv_constant(ha))
    assert at(T,4,b)==red(alpha*(b-a)*sb*inv_constant(hb))
    T4=lambda e:ev(L4,e)
    nodes=(a,b,c,x)
    vals=[
        -red((alpha*(b-a)*inv_constant(ha))**2*sa*T4(a)),
        -red((alpha*(b-a)*inv_constant(hb))**2*sb*T4(b)),
        -red(4*sc*Z*Z*T4(c)),
        -red(k*k*sx*Z*Z*T4(x)),
    ]
    V=prod(nodes[j]-nodes[i] for i,j in combinations(range(4),2))
    R=zero
    for i,e in enumerate(nodes):
        oth=[v for j,v in enumerate(nodes) if j!=i]
        D=prod(s-v for v in oth)
        W=(-1)**(3-i)*prod(oth[j]-oth[h] for h,j in combinations(range(3),2))
        assert red(V-W*at(D,4,e))==0
        R+=red(D*W*vals[i])
    R=red(R)
    assert R.degrees()[4]==3
    DD=red(V*T*T*T4(s)+S*R)
    assert DD.degrees()[4]==8 and coeff(DD,4,8)==red(V*beta**2)
    assert all(not at(DD,4,v) for v in nodes)
    K=quo(DD,prod(s-v for v in nodes),4)
    assert K.degrees()[4]==4
    Dp=DD.derivative(4)
    W=red(4*sc*at(Dp,4,x)-k*k*sx*at(Dp,4,c))
    Q4=quo(red(alpha*(b-a)*at(S,4,g*s)-at(T,4,g*s)*H4),red((s-A)*(s-B)),4)
    assert Q4.degrees()[4]==3
    return W,Q4,K,DD,T,V,R

def divr(A,B,i):
    m=B.degrees()[i]
    bd=inv_constant(coeff(B,i,m))
    Y=C.gens()[i]
    D=zero
    while A and A.degrees()[i]>=m:
        n=A.degrees()[i]-m
        w=red(coeff(A,i,m+n)*bd)*Y**n
        D+=w;A=red(A-w*B)
    return D,A

def gcdg(A,B):
    while B:A,B=B,divr(A,B,2)[1]
    return red(A*inv_constant(coeff(A,2,A.degrees()[2])))
def factors_deflate(A,units):
    ex=[]
    for v in units:
        j=0
        while A:
            out,rem=divr(A,v,2)
            if rem:break
            A=out;j+=1
        ex.append(j)
    return A,ex
def truth(front):
    (A,B,ha,hb,a,b,c,x,d,k,H4),(S,E2,U,sa,sb,sc,sx),(alpha,beta,Z)=setup(front)
    W,Q4,K,DD,T,V,R=regular(front)
    assert alpha.degrees()[2]==5 and beta.degrees()[2]==7
    assert gcdg(alpha,beta)==one
    guard_list=(g,x-a,x-b,c-a,c-b,sc,sx)
    W0,mult=factors_deflate(W,guard_list)
    assert W.degrees()[2]==30 and mult==[3,1,1,1,1,1,1] and W0.degrees()[2]==17
    assert W==red(W0*g**3*(x-a)*(x-b)*(c-a)*(c-b)*sc*sx)
    print(front,'exact tail total-loss gcd 1; degree30→17 via true gamma3, four clock gaps, ell3(c)ell3(x)',flush=True)
    return W0
