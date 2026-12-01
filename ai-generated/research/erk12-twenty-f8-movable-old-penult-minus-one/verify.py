"""Exact penultimate-only μ=−1 boundary for the distinct movable-old splice."""
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from math import prod
from flint import nmod_poly,fq_default_ctx
import sympy as S

d=Path(__file__).resolve().parent.parent/'erk12-twenty-f8-movable-old-r-third'/'verify.py'
spec=spec_from_file_location('pure_pair',d)
u=module_from_spec(spec)
spec.loader.exec_module(u)

p,s,z,X=u.p,u.s,u.t,u.X
G,H,I=u.G,u.G4,u.I
g=G(S.Integer(1))
P=X*(X-1)*(X-s)

def contact():
    coeff=[]
    for i in range(3):
        F=I(P*X**i)
        a=g*F.subs(X,p)-p*G(p)*F.subs(X,1)
        coeff.append(S.cancel(a/(p*(p-1))))
    assert all(q.is_polynomial(p,s)for q in coeff)
    a,b,c=coeff; T=z
    N=12*T*T-45*T+40;D=15*(T-2)**2;C=T*N-2*D
    K=3*T*T*N*N-15*T*N*D+20*D*D
    U=T*D*c-(T*N+2*D)*b+2*N*a
    V=S.cancel((120*T*(T-2)*(b*D-a*N)*(N-D)*(N-s*D)+
               N*N*K*(b*T-2*a)*(2-s*T))/C)
    V,rem=S.div(V-48*(s-1)*U,T-2,T)
    assert rem==0
    V,rem=S.div(V-72*(s-1)*(T-3)*U,N-D,T)
    assert rem==0 and S.degree(V,T)==6 and S.discriminant(N-D,T)==-15
    return u.fm(U),u.fm(V)

def equations():
    d=S.cancel((H(p)*G(s)-H(s)*G(p))/(s-p))
    Nn=d*(X-p)*G(X)+G(s)*(G(p)*H(X)-H(p)*G(X))
    M=S.cancel(Nn.subs(X,z)/((z-p)*(z-s)))
    h=P*(X-p)
    hs=[I(h),I(X*h)]
    a=[g*f.subs(X,p)-p*G(p)*f.subs(X,1)for f in hs]
    b=[s*G(s)*f.subs(X,z)-z*G(z)*f.subs(X,s)for f in hs]
    D=S.cancel((a[0]*b[1]-a[1]*b[0])/(p*(p-1)*s*z*(z-s)))
    assert D.is_polynomial(p,s,z)
    r=1-p;ell=1-z
    Z=ell**3*(6*ell**2-15*r*ell+10*r*r)
    E=Nn.subs(X,1)*(-G(p)*Z+G(z)*r**5)+g*r*S.diff(Nn,X).subs(X,p)*Z
    guards=[u.fm(e)for e in (p,s,p-1,s-1,p-s,G(p),G(s),d,Nn.subs(X,0),Nn.subs(X,1),
                            S.diff(Nn,X).subs(X,p),S.diff(Nn,X).subs(X,s))]
    A,B=contact(); M=u.fm(M)
    def live(F,G):
        R=F.resultant(G,'t')
        c,fac=R.factor()
        assert R==c*prod(f**m for f,m in fac)
        fs=[(f,m)for f,m in fac if all(a%f for a in guards)]
        (f,m),=fs
        assert m==1
        return u.bivar(f)
    C,L,O=[live(F,G)for F,G in ((A,B),(M,u.fm(D)),(M,u.fm(E)))]
    assert [f.degrees()for f in (C,L,O)]==[(36,12),(40,20),(48,12)]
    return C,L,O

if __name__=='__main__':
    C,L,O=equations()
    R,degree_bound=u.interpolate_result(C,O)
    assert degree_bound==R.degree()==1008
    J=R//R.content()
    u.irred(J,(13,19,37))
    print('three live bidegrees (36,12), (40,20), (48,12); exact irreducible last label 1008')
    prime,s0,p0=19,5,12
    u.root_guard(J,prime,s0)
    A,B=[u.at(h,s0,prime)for h in (C,O)]
    assert (A.degree(),B.degree())==(36,47)
    assert A.gcd(B)==nmod_poly([-p0,1],prime)
    K=fq_default_ctx(prime,degree=1)
    P0,S0=K(p0),K(s0)
    r=1-P0
    data=u.high_at(K,P0,S0)
    assert not isinstance(data[0],str)
    F,X,Gp,M=data
    assert [int(x)for x in M.coeffs()]==[1,2,17,0,1]
    NN=(X-P0)*(X-S0)*M
    assert M.gcd(Gp).degree()==0
    def Ig(f):
        return F([K(0)]+[x/(i+1)for i,x in enumerate(f.coeffs())])
    h=X*(X-1)*(X-P0)*(X-S0)
    J0,J1=Ig(h),Ig(X*h)
    g=Gp(1)
    a=g*J0(P0)-P0*Gp(P0)*J0(1)
    b=g*J1(P0)-P0*Gp(P0)*J1(1)
    D=a*(S0*Gp(S0)*J1-X*Gp*J1(S0))-b*(S0*Gp(S0)*J0-X*Gp*J0(S0))
    Z=(1-X)**3*(6*(1-X)**2-15*r*(1-X)+10*r*r)
    E=NN(1)*(-Gp(P0)*Z+Gp*r**5)+g*r*NN.derivative()(P0)*Z
    assert E.gcd(M)==X+12
    assert D.gcd(M).degree()==0
    print('place (19,s=5,p=12): old x=7, no true third-last q over any residue extension')
    print('PASS: actual penultimate-only μ=-1 fails ordinary order twelve')
