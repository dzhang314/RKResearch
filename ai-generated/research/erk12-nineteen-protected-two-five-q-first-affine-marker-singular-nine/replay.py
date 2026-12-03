import sympy as s
x,X,t=s.symbols('x X t')
D5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
R=s.Rational
dz=D5(2*t)
slope=R(4,9)*D5(3*t)-dz
L=lambda y:dz+(y-2)*slope
mr=s.factor(-R(8,3)*D5(4*t)/L(s.S(4))-R(112,3))
C=32/mr
V=-56-60*C
tau=V*C/16
A=s.factor((C-(x-4)*tau)*(4*x-9)+3*(x-2)*(x-3))
E=X*(X-1)*(X-2)*(X-3)*(X-4)
JE=s.integrate(E,(X,0,x))
D=-(x-4)/2
Wx=s.factor(-JE/D)
assert Wx==x*x*(x-4)*(2*x*x-8*x+9)/6
B=s.factor((x*D5(t*x)+R(3,2)*Wx*L(x))/x)
an,den=s.fraction(A)
witness=s.Poly(L(s.S(4))*s.fraction(mr)[0],t)
assert s.rem(witness.as_expr()**3,den,t)==0

B3=s.div(B,(x-2)*(x-3),x)
assert B3[1]==0
B3=s.fraction(s.factor(B3[0]))[0]
res=s.resultant(an,B3,x)
assert (s.degree(res,t),s.degree(an,x),s.degree(B3,x))==(40,2,3)
fac=s.factor_list(res)[1]
S35=next(f for f,m in fac if s.degree(f,t)==35)
assert all(m==1 for _,m in fac)
assert s.cancel(res/(D5(4*t)*S35)).is_Rational and res!=0
det0=s.factor((R(-6,7)-(x-4)*R(12,49))*(4*x-9)+3*(x-2)*(x-3))
assert s.factor(det0-9*(x-4)*(11*x-23)/49)==0
for g,_ in s.factor_list(D5(4*t))[1]:
    if s.degree(g,t)==1:
        t0=s.solve(g,t)[0]; K=s.QQ
    else:
        t0=s.CRootOf(g,0); K=s.QQ.algebraic_field(t0)
    assert s.gcd(s.Poly(det0,x,domain=K),s.Poly(B3.subs(t,t0),x,domain=K)).monic()==s.Poly(x-4,x,domain=K)
print('degree-40 projection exactly D5(4t) times degree35; both full fixed fibres require x=4',flush=True)

import flint
G=next(g for g,m in s.factor_list(res)[1] if s.degree(g,t)==35)
def run(prime):
    gp=flint.nmod_poly(list(map(int,reversed(s.Poly(G,t).all_coeffs()))),prime)
    assert gp.degree()==35
    _,factors=gp.factor()
    assert all(m==1 for _,m in factors)
    out=[]
    for g,_ in factors:
        KF=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(prime)(list(map(int,g.coeffs()))),var='t',fq_type='FQ_NMOD',check_modulus=False)
        CC=flint.fq_default_poly_ctx(KF)
        X=CC([KF.zero(),KF.one()])
        T=KF.gen()
        cv=lambda v:KF(int(v)%prime)
        Z,R=cv(3),cv(4)
        P=cv(2)
        def obs(f):
            ret=[KF.zero()]*(s.degree(f,x)+1)
            for (i,j),a in s.Poly(f,x,t).terms():
                ret[i]+=cv(a)*T**j
            return CC(ret)
        a,b=obs(an),obs(B3)
        assert a.degree()==2 and b.degree()==3, ('x leaders',g.degree(),a.degree(),b.degree())
        fc=a.gcd(b)
        assert fc.degree()==1, ('x gcd',g.degree(),fc.degree())
        X0=-fc[0]/fc[1]
        assert not (X0*(X0-2)*(X0-3)*(X0-4)).is_zero(), ('clock guards',g.degree())
        def S5(y):return -(y*(Z-2)**2+Z*Z-7*Z+12)/P
        def D(y):return S5(y)+(3+Z+R)/cv(5)
        def K(y):return y*(y-2)*(y-Z)
        def Er(y):return (y-1)*K(y)
        def E(y):return (y-R)*Er(y)
        def Br(y):return y**5/cv(5)-(3+Z)*y**4/cv(4)+(2+3*Z)*y**3/cv(3)-Z*y*y
        def B1(y):return y**6/cv(6)-(3+Z)*y**5/cv(5)+(2+3*Z)*y**4/cv(4)-2*Z*y**3/cv(3)
        def Bs(y):return B1(y)+(5*S5(y)+3+Z)*Br(y)
        assert not D(X0).is_zero(), ('D(x)',g.degree())
        scale=D5(2*T)
        m=4*D5(3*T)/cv(9)-scale
        La=lambda p:scale+(p-2)*m
        assert not scale.is_zero() and not La(R).is_zero(), ('scale',g.degree())
        Mr=-cv(8)*D5(4*T)/(cv(3)*La(R))-cv(112)/cv(3)
        Mx=-Bs(X0)/D(X0)
        assert all(not a.is_zero() for a in (Mr,Mx,E(X0))), ('Mr,Mx,E(x)',g.degree())
        Cstar=K(R)**2/(2*Mr)
        V=R+R*(R-1)*(2*Z+1-3*R-5*Cstar)
        assert not V.is_zero()
        tau=V*(R-2)*(R-Z)/Mr

        def Ps(y):return -K(y)*(3*y*y-2*(Z+2)*y+2*Z)-5*Cstar*Er(y)
        delta=(Ps(X0)-tau*(Mx-5*E(X0)))/E(X0)
        def psi(y):return Cstar-(y-R)*tau-delta*D(y)

        wd=3*La(X)
        wn=-2*X*D5(T*X)
        mn=wn-5*Br(X)*wd
        poly_y=psi(X)*mn-(K(X)**2/cv(2)+delta*Bs(X))*wd
        Y2,ry=divmod(poly_y,X*(X-2)*(X-Z)*(X-R)*(X-X0))
        assert ry.is_zero() and Y2.degree()==2,('y deg',g.degree(),Y2.degree(),ry.degree())

        def JF(y):return 132*y**7/cv(7)-55*y**6+60*y**5-30*y**4+cv(20)*y**3/cv(3)-y*y/cv(2)
        Wr=Mr+5*Br(R)
        Wx=Mx+5*Br(X0)
        W2=-cv(4)/cv(3)
        Wz=-Z**3*P/cv(12)
        Gr=Mr
        Gx=Mx+5*(X0-R)*Mx*Er(R)/Mr
        reads=[(cv(2),W2,KF.zero()),(Z,Wz,KF.zero()),(R,Wr,Gr),(X0,Wx,Gx)]
        rows=[[w,y*w,y*y*w,JF(T*y),h] for y,w,h in reads]

        def det(mat):
            a=[list(row) for row in mat]
            acc=KF.one()
            for j in range(len(a)):
                k=next((k for k in range(j,len(a)) if not a[k][j].is_zero()),None)
                if k is None:return KF.zero()
                if k!=j:
                    a[k],a[j]=a[j],a[k]
                    acc=-acc
                z=a[j][j]
                acc*=z
                for i in range(j+1,len(a)):
                    c=a[i][j]/z
                    for l in range(j+1,len(a)):a[i][l]-=c*a[j][l]
            return acc

        cof=[det([o[:j]+o[j+1:] for o in rows])*(-1 if j%2 else 1)
             for j in range(5)]
        kx=(D(X)*mn+Bs(X)*wd)/E(X0)
        kr=((X-R)*mn-kx*(Mx-5*E(X0)))/Mr
        Gn=mn+5*(kx*Er(X0)+kr*Er(R))
        last=[wn,X*wn,X*X*wn,JF(T*X)*wd,Gn]
        G7=sum((c*v for c,v in zip(cof,last)),CC([]))
        assert Y2.gcd(G7).degree()==0,('y gcd',g.degree(),Y2.gcd(G7).degree())
        out.append((g.degree(),G7.degree()))

    return sorted(out)

expect={13:[(3,8),(32,8)],37:[(1,8),(1,8),(4,8),(4,8),(9,8),(16,8)]}
from hashlib import sha256
dig=sha256(",".join(str(c) for c in reversed(s.Poly(G,t).all_coeffs())).encode()).hexdigest()
print('degree35 coefficient SHA256',dig,flush=True)
for prime,expected in expect.items():
    actual=run(prime)
    assert actual==expected
    print('H35',prime,actual,flush=True)
