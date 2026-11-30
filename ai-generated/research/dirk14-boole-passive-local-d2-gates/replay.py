"""Undivided fifth and sixth marked gates in the passive local-D2 chart."""
from functools import reduce
from operator import mul

import sympy as S
from sympy.polys.fields import field
from sympy.polys.rings import ring

K,a,t,x=field("a,t,x",S.QQ)
R,y=ring("Y",K)
Z,O=K.zero,K.one
P=lambda c:R.ground_new(c)
aa,tt,xx=S.symbols("a t x")


def prod(v):
    return reduce(mul,v,O)


def val(f,x):
    return sum((c*x**k if k else c for (k,),c in f.items()),Z)


def J(f,x):
    return sum((c*x**(k+1)/(k+1)for (k,),c in f.items()),Z)


def tf(f,x,slots):
    return sum((c*val(slots[k],x)for (k,),c in f.items()),Z)


def moment(f,x,h,slots):
    return J(f,x)+h*tf(f,x,slots)


def cards(nodes):
    return [prod(y-p for j,p in enumerate(nodes)if j!=i)/
            prod(z-p for j,p in enumerate(nodes)if j!=i) for i,z in enumerate(nodes)]


def row(nodes,x,h,T):
    return [moment(v,x,h,T)for v in cards(nodes)]


def dot(a,b):
    return sum((r*s for r,s in zip(a,b)),Z)


def fit(nodes,target):
    return sum((c*f for c,f in zip(target,cards(nodes))),R.zero)


def coeff2(f):
    v0,vp,vm=f(Z),f(O),f(-O)
    return v0,(vp-vm)/2,(vp+vm)/2-v0


def clear(q,den,num):
    return q[0]*den**2+q[1]*num*den+q[2]*num**2


def same_golden(p,q):
    n=(p-q).numer.as_expr(aa,tt,xx)
    Qt=S.QQ.frac_field(aa,xx)
    assert S.Poly(n,tt,domain=Qt).rem(
        S.Poly(tt**2-3*aa*tt+aa**2,tt,domain=Qt)).is_zero


def first_four():
    lam=3*(a-1)*(a-2)
    T=[P(0),P(0),P(0),P(lam)]
    ha=a**3/(36*(a-1))
    ht=t**3*(2*a-t)/(36*(a-1)*(2*t-a))
    r2=row([Z,O,a],a,ha,T)
    r3=row([Z,O,a,t],t,ht,T)
    hs=[Z,K(1)/12,ha,ht]
    assert r2[1]/6==ha and r3[1]/6==ht
    assert dot(r2,[v**3 for v in (Z,O,a)])==a**4/4+lam*ha
    T4=fit([a,t],[(dot(w,[v**4 for v in origins])-s**5/5)/h
                  for origins,w,s,h in (([Z,O,a],r2,a,ha),([Z,O,a,t],r3,t,ht))])
    R0=fit([a,t],[dot(r2,hs[:3])/ha,dot(r3,hs)/ht])
    T.append(T4)
    return T,R0,hs,r2,r3


def fifth():
    T,R0,hs,r2,r3=first_four()
    s,p=a+t,a*t
    k=s*s-6*p
    difference=(4*s*s-21*p)*x+p*s
    clock_gate=k*x+p*s
    M=y*(y-a)*(y-t)*(y-x)
    den=6*val(M,O)-tf(M,x,T)
    num=J(M,x)
    assert den==-3*(a-1)*difference/(5*(t-2*a))
    assert num==-x**3*(3*x*x-5*s*x+10*p)/60
    def defect(v):
        return dot(row([Z,O,a,t,x],x,v,T),[*hs,v])-v*val(R0,x)
    c=coeff2(defect)
    assert clear(c,den,num)==-3*(a-1)*x**3*(x-a)*(x-t)*clock_gate**2/(
        100*(t-2*a)**2*(2*t-a))
    assert difference-clock_gate==3*(s*s-5*p)*x

    u=-p*s/k
    precursor_height=-u**3*(t-2*a)*(5*s*s-24*p)/(36*(a-1)*s*k)
    m5=y*(y-a)*(y-t)*(y-u)
    assert (6*val(m5,O)-tf(m5,u,T))*precursor_height==J(m5,u)
    # At the original zero denominator use the unsquared literal read,
    # not the generic ratio. Divisibility is checked before specialization.
    def polar_defect(g):
        return dot(row([Z,O,a,t,s],s,g,T),[*hs,g])-g*val(R0,s)
    polar=coeff2(polar_defect)
    hp=s*s*(t-2*a)/(36*(a-1))
    curvature=-3*(-3*a+2*t)*(a-1)/(5*a**3)
    for p0,p1 in zip(polar,(curvature*hp**2,-2*curvature*hp,curvature)):
        same_golden(p0,p1)
    same_golden(precursor_height,hp)
    same_golden(u,s)

    earlier=[Z,O,a,t]
    fifth_row=row(earlier,u,precursor_height,T)+[Z]
    old=[*earlier,u]
    hs=[*hs,precursor_height]
    assert fifth_row[1]/6==precursor_height
    assert all(dot(fifth_row,[v**j if j else O for v in old])==
               u**(j+1)/(j+1)+precursor_height*val(T[j],u) for j in range(5))
    assert dot(fifth_row,hs)==precursor_height*val(R0,u)
    print("Undivided fifth gate is the square of the guarded affine clock condition.")
    print("The zero fifth scalar pivot is exactly a guarded golden-ratio fiber.")
    print("Its literal marked quadratic forces the same fifth height and zero actual self.")
    return T,R0,hs,r2,r3,fifth_row,old


def sixth():
    T,R0,hs,r2,r3,r4,old=fifth()
    u=old[-1]
    rs=(r2+[Z]*2,r3+[Z],r4)
    sample=[a,t,u]
    T5=fit(sample,[(dot(w,[v**5 for v in old])-z**6/6)/h
                   for z,h,w in zip(sample,hs[2:],rs)])
    R1=fit(sample,[dot(w,[v*h for v,h in zip(old,hs)])/g
                   for w,g in zip(rs,hs[2:])])
    T.append(T5)
    M6=y*(y-a)*(y-t)*(y-u)*(y-x)
    den=6*val(M6,O)-tf(M6,x,T)
    num=J(M6,x)
    M5=prod(y-v for v in old)
    M=val(M5,x)
    d0,d1=J(M5,x)/M,tf(M5,x,T)/M

    s,p=a+t,a*t
    z=s*s
    k=z-6*p
    sep=x**3*(x-u)**3*(x-a)*(x-t)
    n0=3*k*(z-4*p)*(5*z-24*p)*x+2*s*p*(2*z-9*p)*(7*z-33*p)
    n1=10*k*(z-4*p)*(2*z-9*p)*x*x+\
        s*p*(35*z*z-309*z*p+684*p*p)*x-2*z*p*p*(2*z-9*p)
    outer=-(a-1)*k/(50*(t-2*a)**2*(2*t-a)*(5*z-24*p)**2)
    for j,(Rj,want) in enumerate(zip((R0,R1),(n0,n1))):
        H=fit(old,[v**j*h if j else h for v,h in zip(old,hs)])
        xxj=x**j if j else O
        c=(J(H,x)-d0*val(H,x),tf(H,x,T)+d0*xxj-d1*val(H,x)-val(Rj,x),
           d1*xxj)
        assert clear(c,den,num)==sep*outer*want/(j+1)
    res=S.resultant(n0.numer.as_expr(aa,tt,xx),n1.numer.as_expr(aa,tt,xx),xx)
    target=10*p*p*(2*z-9*p)**3*(z-4*p)*z*k**3
    assert S.Poly(res,aa,tt) in (S.Poly(target.as_expr(aa,tt,xx),aa,tt),
                                S.Poly(-target.as_expr(aa,tt,xx),aa,tt))
    print("Both sixth equations verified undivided, with live separation and scalar-height factors.")
    print("The linear/quadratic resultant is 10 a²t²(t−2a)³(2t−a)³(t−a)²(a+t)²K³, up to sign.")
    print("No sixth physical row in the remaining passive-overlap local-D2 topology.")


if __name__=="__main__":
    sixth()
