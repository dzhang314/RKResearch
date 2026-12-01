"""Two movable scalar controls for the local-D1 double-center causal projection."""
import sympy as S
from sympy.polys.rings import ring

F=S.QQ.frac_field("a","r")
a,r=F.gens
R,Y=ring("Y",F)
Z,O=F.zero,F.one
q=lambda u,v=1:F.convert(S.QQ(u,v))
I=lambda f:sum((v/(2*i+1)for (i,),v in f.items()),Z)
A=Y*(Y-1)*(Y-a)
M=-I(A)
J0=-(Y-1)**2*(2*Y+1-3*a)/12
J1=-Y**3/7+(1+a)*Y**2/5-a*Y/3
S0=A*(Y-r*r)
S1=Y*(M-r*(J1-J0))
ab=I(S0*Y)*I(S1)-I(S0)*I(S1*Y)
c1=(I(S0)*I(S1*Y**2)-I(S0*Y**2)*I(S1))/ab
c0=(I(S0*Y**2)*I(S1*Y)-I(S0*Y)*I(S1*Y**2))/ab
Q=Y**2+c1*Y+c0
P=(Y-r*r)*Q
s=r*r-c1
t=c0-r*r*c1

def num(V):
    return I(V*Y**2)+(Y-s)*I(V*Y)+(Y**2-s*Y+t)*I(V)

def coeff(inv,V):
    pol=(inv*V)%P
    return pol.get((2,),Z)

def traces():
    th=num(A)
    inv,_,_=th.gcdex(P)
    yi,_,_=Y.gcdex(P)
    d=inv*yi
    q0=-num(Y*J0);q1=M*num(Y)
    m=[coeff(v,w) for v,w in ((d,q0),(inv,q0),(d,q1),(inv,-num(Y*J1)),(inv,q1))]
    kk0,kk1=-I(P*J0)/P.get((0,),Z), M*I(P)/P.get((0,),Z)
    return th,m,kk0,kk1

def run():
    th,m,k0,k1=traces()
    assert m[1] and m[3]
    cubic=429*a**3-441*a**2+155*a-15
    assert (10*(a-1)**2*m[3])==cubic*m[1]
    c=F.field.new(m[1].numer,((a-1)**2*ab).numer)
    assert c and not max(map(sum,c.numer)) and not max(map(sum,c.denom))
    print("Exact regular M02 liveness and M11/cubic identity.")
    xx=S.symbols("xx")
    f=429*xx**3-441*xx**2+155*xx-15
    f0=S.Poly(f,xx,domain=S.QQ)
    assert f0.is_irreducible and 882**2-4*1287*155<0
    assert f0.eval(S.Rational(15,100))<0<f0.eval(S.Rational(16,100))
    K=S.QQ.algebraic_field(S.CRootOf(f,0))
    print("Unique real early square, guarded in (15/100,16/100).")
    T,u=ring("u",K)
    z,jj=K.zero,K.one
    powers=[K.unit**i for i in range(30)]
    def interp(poly):
        B={}
        for (i,j),c in poly.items():
            B[(j,)]=B.get((j,),z)+powers[i]*K.convert(c)
        return T.from_dict(B)
    def fd(fq):return interp(fq.numer),interp(fq.denom)
    xp=[fd(v) for v in m]

    Hraw=fd(m[0]*k1-m[2]*k0)[0]
    delta=fd(ab)[0]
    assert not xp[3][0]
    ev=xp[0][0].gcd(xp[2][0])
    assert ev.degree()==3 and ev.gcd(delta).degree()==3
    print("The even support column cannot vanish off the old polar locus.")
    assert Hraw
    H=Hraw
    while H.gcd(delta).degree()>0:
        H=H.exquo(H.gcd(delta))
    H=H.monic()
    assert H.degree()==5
    print("Exact remaining regular compatibility degree:",H.degree())
    assert all(a.gcd(H).degree()==0 for a,b in [xp[0],xp[2]])
    def residue(fq):
        p,q=fd(fq)
        i,j,g=q.gcdex(H)
        assert i*q+j*H==g==T.one
        return (i*p)%H
    k=residue(k0); mm=residue(m[0])
    t0,t1,t2=[residue(th.get((i,),Z))for i in range(3)]
    cc0,cc1=residue(c0),residue(c1)
    S0=2*k+2*mm*t0
    S1=2*mm*t1
    S2=2*mm*t2
    A0=[S0%H,S1%H,S2%H]
    B0=[(3*k+3*mm*t0)%H,(3*mm*t1-mm*t0)%H,(3*mm*t2-mm*t1)%H,(-mm*t2)%H]
    def mul(v,w):
        r=[T.zero]*(len(v)+len(w)-1)
        for i,a in enumerate(v):
            for j,b in enumerate(w):r[i+j]=(r[i+j]+a*b)%H
        return r
    SS=mul(A0,A0);FF=[T.zero]+mul(B0,B0)
    v=[( (SS[i] if i<len(SS)else T.zero)-x)%H for i,x in enumerate(FF)]
    rr=u*u%H
    at=T.zero
    for x in v[::-1]:at=(rr*at+x)%H
    assert at.gcd(H).degree()==0
    w=v[:]
    for k in range(len(w)-1,1,-1):
        w[k-1]=(w[k-1]-cc1*w[k])%H
        w[k-2]=(w[k-2]-cc0*w[k])%H
    f,g=w[:2]
    Tq=(f*f-cc1*f*g+cc0*g*g)%H
    assert Tq.gcd(H).degree()==0
    print("Guarded denominators are units modulo the compatibility polynomial.")
    print("Last physical arm ratio: gcd degrees 0 (fourth square), 0 (other two squares).")
    print("No regular moving-radius local-D1 chart of order twelve; singular fourth gate not asserted.")
    return H

if __name__=="__main__":run()
