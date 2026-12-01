"""Exact rational coefficients for a generic monic cubic P and theta."""
import sympy as s
PV,theta,a0,a1,a2=s.symbols('p theta a0 a1 a2')
def F(a):
    return a if isinstance(a,s.Poly) else s.Poly(a,PV,theta,a0,a1,a2,domain='QQ')
p=F(PV);t=p.mul_ground(s.Rational(1,2));u=t**3
Z,O=F(0),F(1)
def mul(a,b):
    c=[Z]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):c[i+j]+=v*w
    return c
def add(a,b,sgn=1):
    c=[Z]*max(len(a),len(b))
    for i,v in enumerate(a):c[i]+=v
    for i,v in enumerate(b):c[i]+=sgn*v
    return c
def scale(a,h):return [v*h for v in a]
def ev(f,z):
    ans=Z
    for c in f[::-1]:ans=ans*z+c
    return ans
def quo(f,s):
    f=[F(a) for a in f]
    q=[Z]*(len(f)-1);q[-1]=f[-1]
    for k in range(len(q)-2,-1,-1):q[k]=f[k+1]+s*q[k+1]
    assert not f[0]+s*q[0]
    return q
def exact_polynomials():
    P=[F(a0),F(a1),F(a2),O]
    a=F(theta)
    Pt,Pp=ev(P,t),ev(P,p)
    R=p-a
    Pprime=ev([i*P[i] for i in range(1,4)],p)
    alpha=t*Pp*R
    beta=t*Pp-R*(Pp+t*Pprime)
    l0=alpha-p*beta; L=[l0,beta]
    RP=[20*t*t,-15*t,3]
    E=add(scale(mul(P,L),4*u),scale(mul([0,-a,1],RP),t*Pp*Pp),-1)
    e=quo(quo(E,p),p)
    assert len(e)==3
    DD=scale(P,u);DD[2]-=p*Pt;DD[3]+=Pt
    K0=mul([0,-p,1],DD)
    # J[X(X-p)Dflat]/X²
    K=[K0[k].mul_ground(s.Rational(1,k+1)) for k in range(1,len(K0))]
    def remC(z):
        z=[F(v) for v in z]+[Z]*max(0,3-len(z))
        for i in range(len(z)-1,2,-1):
            z[i-1]+=5*t*z[i];z[i-2]-=(t*t).mul_ground(s.Rational(20,3))*z[i]
        return z[:3]
    def extra(Q):
        U=mul([p*p,-2*p,1],Q)
        a,b,c=remC(U)
        d,e,f=remC([0]+U)
        g,h,i=remC(mul(K,L))
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    def phi(Q):
        q0,q1,q2=Q
        return t*(6*alpha+8*t*beta)*(5*t*q2+q1)+(alpha+t*beta)*(3*q0-20*t*t*q2)
    C0=phi([0,-a,1]);C1=phi([a,-1,0])
    HH=[-a*C0,C0-a*C1,C1]
    Ealt=e[2]*C0*C0-e[1]*C0*C1+e[0]*C1*C1
    Lnorm=l0*l0+5*t*l0*beta+(t*t*beta*beta).mul_ground(s.Rational(20,3))
    divisor=p**3*Lnorm
    E8,rem=Ealt.div(divisor)
    assert not rem and E8*divisor==Ealt
    E8extra=extra(HH)
    E10extra=extra(e)
    C10=120*t**3+40*t*t*P[2]+12*t*P[1]+3*P[0]
    results=[E8,E8extra,C10,E10extra]
    assert [f.degree(PV) for f in (Ealt,Lnorm,*results)]==[21,10,8,29,3,29]
    # A specialization commutes with the universal exact quotient at 479.
    assert all(int(c.q)%479 for f in (Ealt,Lnorm,*results) for c in f.coeffs())
    return results
if __name__=='__main__':
    print('Universal characteristic-zero p degrees: 8/29 and 3/29.')
    exact_polynomials()
