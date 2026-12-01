"""All real second heights at second clock twice the first: exact fifth cap."""
from field import K,Q,O,Gq,Gm
from moving import moving,magnitude
from sympy import symbols,Rational as R,Poly,integrate,cancel,expand,discriminant,factor

def ingress():
    x,z,q,h=symbols("x z q h")
    xs=[0,1,2,z];H=[0,R(1,6),q,h]
    R0=z/2+(z-1)*(R(4,3)-q)*(1-3*q)/(6*q)
    from math import prod
    out=[]
    for i,v in enumerate(xs):
        p=Poly(prod(x-u for j,u in enumerate(xs)if j!=i),x)
        out.append((integrate(p.as_expr(),(x,0,z))+h*(p.nth(2)+3*z*p.nth(3)/2))/p.eval(v))
    G=(108*q*h*h+magnitude(q,z)*h+3*q*q*z**5-3*q*q*z**4-q*z**5+4*q*z**4)
    assert cancel(72*q*z*(z-1)*(sum(x*y for x,y in zip(out,H))-h*R0)-G)==0
    a=18*q*q-21*q+8
    b=-324*q**4+1350*q**3-1836*q*q+912*q-128
    c=9*q*q-18*q+8
    assert expand(discriminant(G,h)-4*z*z*(z-1)**2*(a*a*z*z+b*z+c*c))==0
    assert expand(b*b-4*a*a*c*c+288*q*(3*q-4)**3*(3*q-2)**2*(3*q-1))==0
    for k,p1,p2 in [(R(1,3),z/6,z**3/6),(R(2,3),z*z/6,z*z*(z+2)/18),
                     (R(4,3),z**3/6,z*z/6)]:
        assert expand(G.subs(q,k)-108*k*(h-p1)*(h-p2))==0
    print("Exact third equation; every generic real branch rationalizes, and all three exceptional heights split exactly.")

def general():
    q,m=K(Gq),K(Gm)
    f,z,hz,w,hw,(k,e1,e2,Fw)=moving(q)
    a=18*q*q-21*q+8
    U,V,W=3*q-4,3*q-2,3*q-1
    g=a*a-m*m
    b1=18*q*q-39*q+m+8
    b2=18*q*q-27*q+m+8
    d=18*q*q-15*q+m
    r=15*q-m-8
    P=(2916*q**6-13608*q**5+324*q**4*m+21789*q**4-810*q**3*m-18603*q**3+
       9*q*q*m*m+738*q*q*m+9684*q*q-3*q*m*m-360*q*m-2688*q+4*m*m+64*m+256)
    F=(162*q**4+54*q**3*m+513*q**3-180*q*q*m+594*q*q+3*q*m*m-
       60*q*m-672*q+2*m*m+32*m+128)
    M=(2916*q**6-13608*q**5+324*q**4*m+12069*q**4-162*q**3*m-5319*q**3+
       9*q*q*m*m-342*q*q*m+5364*q*q+33*q*m*m-72*q*m-2688*q+4*m*m+64*m+256)
    assert z==2*U*V*b1/g
    assert z-2==-2*(9*q*q+3*q-m-8)*d/g
    assert hz==-r*U*U*V*V*b1**3/(27*q*(a+m)**2*(a-m)**3)
    assert k==-U*V*W*g/(972*q*q*d*d)
    assert e1==U*U*V*V*W*g*b1*b2/(174960*r*q**3*d**3)
    assert e2==-U*V*W*g*P/(174960*r*q**3*d**3)
    assert not P.n.compose(Gq,-18*Gq*Gq+27*Gq-8)+288*Gq*Gq*(3*Gq-2)**2
    assert w==U*V*b1*b2/P
    assert Fw==-U*V*F/(18*q*P)
    assert hw==-q*r*M*U**2*V**2*b2**2*b1**3/(2*F*P**3)
    assert f==-W*g*P**3/(58320*q*q*r*d**3*F*M)
    def at(a):return a.n(Q(1,2),Q(-3))/a.d(Q(1,2),Q(-3))
    assert [at(a)for a in (z,hz,w,hw)]==[Q(5),Q(125,54),Q(5,7),Q(2125,21266)]
    print("Exact generic moving fourth and all actual fifth differences: only earned input and separation poles.")

def special():
    for q,mode in [(2*O/3,"quadratic"),(4*O/3,"trapezoidal"),(O/3,"cubic")]:
        f,z,hz,w,hw,(k,e1,e2,Fw)=moving(q,mode)
        if mode=="quadratic":
            assert k==z/(108*(z-2)**2)
            assert e1==z*z/(1620*(z-2)**3*(z+2))
            assert e2==z*(3-z*z)/(1620*(z-2)**3*(z+2))
            assert w==z/(z*z-3)
            assert Fw==-z*(2*z+7)/(12*(z*z-3))
            assert hw==z*z*(z+2)*(4*z*z-15)/(6*(2*z+7)*(z*z-3)**3)
            assert f==-(z*z-3)**3/(810*(z-2)**3*(z+2)*(2*z+7)*(4*z*z-15))
        elif mode=="trapezoidal":
            assert k==z/(12*(z-2)**2)
            assert e1==-z*z/(360*(z-2)**3)
            assert e2==-z*(3*z-8)/(720*(z-2)**3)
            assert w==-2*z/(3*z-8)
            assert Fw==5*z/(2*(3*z-8))
            assert hw==4*z*z*(15*z-32)/(15*(3*z-8)**3)
            assert f==(3*z-8)**3/(10800*(z-2)**3*(15*z-32))
        else:
            assert k==(z+1)/(8*(z-2)**2)
            assert e1==z*(z+1)/(80*(z-2)**3)
            assert e2==-(z*z-1)/(80*(z-2)**3)
            assert w==z/(z-1)
            assert Fw==-(3*z+1)/(4*(z-1))
            assert hw==z**3*(3*z-5)/(6*(z-1)**3*(3*z+1))
            assert f==-(z-1)**3*(z+1)/(120*(z-2)**3*(3*z-5)*(3*z+1))
    print("All three exact exceptional second-height branches and their actual fourth height guards replayed separately.")

if __name__=="__main__":
    ingress()
    general()
    special()
