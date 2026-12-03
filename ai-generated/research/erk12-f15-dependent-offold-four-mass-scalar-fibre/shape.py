"""Rational high scalar model and live relative mass solve."""
from sympy import Rational as Q, Matrix, Symbol, Poly, cancel, factor, together
r=Symbol("r")
def kernel(c,j):
    return (sum(c**k for k in range(j+1))-(j+1)*c**(j+1))/Q((j+1)*(j+2))
def nodal(values):
    p=[1]
    for c in values:
        p=[-c*p[0]]+[p[i-1]-c*p[i]for i in range(1,len(p))]+[p[-1]]
    return p
def test(c,p):
    return sum(v*kernel(c,j)for j,v in enumerate(p))
def ev(c):return [1,c,c*c]
def ff(c):return [kernel(c,j)for j in range(3)]
def norm(q):return cancel(q)
def addv(x,y):return [a+b for a,b in zip(x,y,strict=True)]
def scl(x,s):return [a*s for a in x]
def det(a,b,c):return Matrix([a,b,c]).det()
def c0(a,b,w,z):
    A=1-a;B=1-b;S=1-w
    sig=-B**2/(A*(3*B-2*A))
    # Reuse saturated raw-first/second normalized taps.
    GA=A*(3*B-2*A)/(2*B*S)*(a-w)*(a-z)
    GB=B/(2*S)*(b-w)*(b-z)
    L=GA*r+GB
    eps=-18*S*B*(A-B)*L/(13*(3*B-2*A))
    gam=(b*GA*r+a*GB)/L
    G=nodal([a,b]);J4=nodal([a,b,w])
    rdead=sig*(b-z)/(a-z)
    R=(a-z)*(r-rdead)
    Jw=test(w,G)
    Ea=test(a,G)+A*(A-B)*(a-w)/4
    check=lambda y: cancel(y)==0
    assert check(sig*Ea+test(b,G)+B*B*(A-B)*(b-w)/(4*(3*B-2*A)))
    u_w=-Ea*R/((w-z)*Jw)
    ell=addv(scl(ev(a),sig),ev(b))
    Y=addv(ev(a),scl(ev(w),-Ea/Jw))
    d=det(ell,Y,ff(z))
    u_z=cancel(-det(ell,Y,addv(addv(scl(ff(a),r),ff(b)),scl(ff(w),u_w)))/d)
    assert Poly(u_z,r).degree()<=1
    q=-sum(v*(c+gam-w-z)*test(c,J4)for c,v in [(a,r),(b,1),(w,u_w),(z,u_z)])+Q(13,180)*(-a+3*b-5*w+3)*eps
    numerator=Poly(cancel(q*L),r)
    assert numerator.degree()<=2
    assert numerator.eval(rdead)==0
    linear=numerator.exquo(Poly(R,r)).monic()
    rlive=linear.all_coeffs()[1]*(-1)
    assert rlive!=rdead
    assert all(cancel(f.subs(r,rlive))!=0 for f in [r,L,R,u_w,u_z,eps])
    return dict(raw=[a,b,w,z],r=rlive,rdead=rdead,Uw=cancel(u_w.subs(r,rlive)),Uz=cancel(u_z.subs(r,rlive)),
                L=cancel(L.subs(r,rlive)),eps=cancel(eps.subs(r,rlive)),gamma=cancel(gam.subs(r,rlive)),
                Jw=Jw,Ea=Ea,d=d,linear=linear,detQ=numerator)

def pcoef(G,amp,p5):
    r0=G["r"]
    u=[amp*r0,amp,amp*G["Uw"],amp*G["Uz"]]
    ep=amp*G["eps"]
    p=[sum(u[j]*c**i for j,c in enumerate(G["raw"]))+ep*int(i==4)for i in range(5)]+[p5]
    H=Matrix([[Q(1,(j+i+2)*(j+i+3))for i in range(6)]for j in range(6)])
    s=H.inv()*Matrix([p[j]-Q(1,(j+8)*(j+9))for j in range(6)])
    return [0,*s,1],u,ep

