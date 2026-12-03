#!/usr/bin/env python3
"""Characteristic-zero finite projection certificate; no factor search in the final variable."""
from functools import reduce
from math import gcd
import sympy as s
import flint

z,r,t,x,Y=s.symbols("z r t x Y")
P=3*z*z-15*z+20
S5=lambda X:-(X*(z-2)**2+z*z-7*z+12)/P
La=lambda X:5*S5(X)+3+z
D=lambda X:(r+La(X))/5
K=lambda X:X*(X-2)*(X-z)
Er=lambda X:(X-1)*K(X)
E=lambda X:(X-r)*Er(X)
J=lambda p:s.integrate(s.expand(p),Y)
Br=J(Er(Y))
B1=J(Y*Er(Y))
Bstar=B1+La(Y)*Br
Q=s.factor(12*P*Bstar/(Y**2*(Y-2)*(Y-z)))
Mr=s.factor(-Bstar.subs(Y,r)/D(r))
C=s.factor(K(r)**2/(2*Mr))
V=s.factor(r+r*(r-1)*(2*z+1-3*r-5*C))
tau=s.factor(V*(r-2)*(r-z)/Mr)
A0=s.factor(-(C-(x-r)*tau)*Q.subs(Y,x)-6*P*D(x)*(x-2)*(x-z))
A=s.factor(A0/(x-r))
a2,a_den=s.fraction(A)
a2=s.Poly(a2,z,r,x).primitive()[1].as_expr()
assert (s.degree(a2,z),s.degree(a2,r),s.degree(a2,x))==(8,4,2)
assert not a_den.has(x)
assert s.cancel(A0.subs(x,r))==0


A1=s.factor(a2.subs(x,1))
assert (s.degree(A1,z),s.degree(A1,r))==(8,4)
D5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
S0=z*z*P*(z-2)
L=lambda y:S0*D5(2*t)+(y-2)*(8*D5(z*t)-z*z*P*D5(2*t))
Je=J(E(Y))
Sm=lambda u:s.factor(u*D(u)*D5(t*u)*S0-s.Rational(3,2)*Je.subs(Y,u)*L(u))

fr,fx=[next(f for f,m in s.factor_list(s.fraction(Sm(y))[0])[1] if s.degree(f,t)==5) for y in[r,1]]
assert s.cancel(Sm(r)/fr+r*(z-r)*(r-2)*(z-2)/40)==0
assert s.cancel(Sm(s.S(1))/fx+(z-2)*(z-1)/40)==0
M=s.resultant(fr,fx,t)

M20=next(f for f,m in s.factor_list(M)[1] if s.degree(f,r)==20)
N=s.resultant(M20,A1,r)
facts={s.degree(g,z):g for g,m in s.factor_list(N)[1] if s.degree(g,z)>2}
H175=facts[175]
J3=facts[3]

assert (s.degree(M20,z),s.degree(M20,r))==(30,20)
assert s.cancel(M/((r-1)**5*z**10*M20)).is_Rational and M!=0
Fsmall=(z-3)**10*(z-2)**10*(3*z-5)**10*z**30*(9*z*z-46*z+60)**10*J3**5
assert s.degree(N,z)==270 and s.cancel(N/(Fsmall*H175)).is_Rational and N!=0
assert J3==9*z**3-39*z*z+50*z-12 and s.Poly(J3,z).is_irreducible
assert s.discriminant(9*z*z-46*z+60,z)==-44
for g,lab in [(s.Poly(z-3,z),'three'),(s.Poly(3*z-5,z),'five thirds'),(s.Poly(J3,z),'cubic')]:
    zz=s.solve(g.as_expr(),z)[0] if g.degree()==1 else s.CRootOf(g.as_expr(),0)
    K=s.QQ if g.degree()==1 else s.QQ.algebraic_field(zz)
    Z=K.from_sympy(zz)
    def obs(f):
      cs=[K.zero]*(s.degree(f,r)+1)
      for (i,j),c in s.Poly(f,z,r).terms():cs[j]+=K(int(c))*Z**i
      return s.Poly.from_list(list(reversed(cs)),r,domain=K)
    ll=s.gcd(obs(A1),obs(M20)).monic()
    if lab=='three':
        assert ll.as_expr()==(r-4)**2 or s.expand(ll.as_expr()-(r-4)**2)==0
        assert D(r).subs({z:3,r:4})==0
    elif lab=='five thirds':
        assert ll.as_expr()==r
    else:
        assert ll.degree()==1
        rv=-ll.rep.to_list()[1]
        PP=3*Z*Z-15*Z+20
        dd=-(K.one*(Z-2)**2+Z*Z-7*Z+12)/PP+(3+Z+rv)/5
        assert not dd
print('exact regular x=1 outer degree 270 and all smaller fixed fibres',flush=True)
import flint
def run(prime):
    gp=flint.nmod_poly(list(map(int,reversed(s.Poly(H175,z).all_coeffs()))),prime)
    assert gp.degree()==175,('z leader',gp.degree())
    _,factors=gp.factor()
    assert all(m==1 for _,m in factors),('z squarefree',)
    out=[]
    for g,_ in factors:
        KF=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(prime)(list(map(int,g.coeffs()))),var='z',fq_type='FQ_NMOD',check_modulus=False)
        CC=flint.fq_default_poly_ctx(KF)
        X=CC([KF.zero(),KF.one()])
        Z=KF.gen(); Z1=KF.one()
        cv=lambda v:KF(int(v)%prime)
        def obs(f,Xi,R=KF.zero()):
            ret=[KF.zero()]*(s.degree(f,Xi)+1)
            for (i,j,k),a in s.Poly(f,z,r,t).terms():
                ret[j if Xi==r else k]+=cv(a)*Z**i*(KF.one() if Xi==r else R**j)
            return CC(ret)
        a,b=obs(A1,r),obs(M20,r)
        assert a.degree()==4 and b.degree()==20, ('r leaders',g.degree(),a.degree(),b.degree())
        fc=a.gcd(b)
        assert fc.degree()==1, ('r gcd',g.degree(),fc.degree())
        R=-fc[0]/fc[1]
        a,b=obs(fr,t,R),obs(fx,t,R)
        assert a.degree()==b.degree()==5, ('t leaders',g.degree(),a.degree(),b.degree())
        fc=a.gcd(b)
        assert fc.degree()==1, ('t gcd',g.degree(),fc.degree())
        T=-fc[0]/fc[1]
        P=3*Z*Z-15*Z+20
        assert not (Z*(Z-2)*(Z-1)*R*(R-1)*(R-2)*(R-Z)*P*T).is_zero(), ('clock guards',g.degree())
        def S5(y):return -(y*(Z-2)**2+Z*Z-7*Z+12)/P
        def D(y):return S5(y)+(3+Z+R)/cv(5)
        def K(y):return y*(y-2)*(y-Z)
        def Er(y):return (y-1)*K(y)
        def E(y):return (y-R)*Er(y)
        def Br(y):return y**5/cv(5)-(3+Z)*y**4/cv(4)+(2+3*Z)*y**3/cv(3)-Z*y*y
        def B1(y):return y**6/cv(6)-(3+Z)*y**5/cv(5)+(2+3*Z)*y**4/cv(4)-2*Z*y**3/cv(3)
        def Je(y):return B1(y)-R*Br(y)
        def JE1(y):return y**7/cv(7)-(3+Z)*y**6/cv(6)+(2+3*Z)*y**5/cv(5)-Z*y**4/cv(2)-R*B1(y)
        def JF(y):return 132*y**7/cv(7)-55*y**6+60*y**5-30*y**4+cv(20)*y**3/cv(3)-y*y/cv(2)
        assert not (D(R)*D(Z1)).is_zero(),('singular D',g.degree())
        scale=D5(2*T)
        m=(8*D5(Z*T)/(Z*Z*P)-scale)/(Z-2)
        La=lambda y:scale+(y-2)*m
        assert not (scale*La(R)*La(Z1)).is_zero(),('marker guard',g.degree())
        wd=3*La(X)
        wn=-2*X*D5(T*X)
        raw=D(X)*wn+Je(X)*wd
        Y2,rem=divmod(raw,X*(X-2)*(X-Z)*(X-R)*(X-1))
        assert rem.is_zero() and Y2.degree()==2,('y leader',g.degree(),Y2.degree(),rem.degree())
        W_r=-Je(R)/D(R)
        W_x=-Je(Z1)/D(Z1)
        # P = X E is a true grade-six model. Its dirty-cleared
        # actual input has support strictly after physical10.
        rows=[[w,y*w,y*y*w,JF(T*y),JE1(y)] for y,w in [
            (cv(2),-cv(4)/cv(3)),(Z,-Z**3*P/cv(12)),(R,W_r),(Z1,W_x)]]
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
        cof=[det([o[:j]+o[j+1:] for o in rows])*(-1 if j%2 else 1) for j in range(5)]
        last=[wn,X*wn,X*X*wn,JF(T*X)*wd,JE1(X)*wd]
        G7=sum((c*v for c,v in zip(cof,last)),CC([]))
        assert Y2.gcd(G7).degree()==0,('y gcd',g.degree(),Y2.gcd(G7).degree())
        out.append((g.degree(),G7.degree()))
    return sorted(out)
from hashlib import sha256
dig=sha256(",".join(map(str,reversed(s.Poly(H175,z).all_coeffs()))).encode()).hexdigest()
print('H175 coefficient SHA256',dig,flush=True)
for prime,expected in [(37,[1,2,10,14,31,42,75]),(53,[1,4,24,146])]:
    assert run(prime)==[(d,8) for d in expected]
    print(prime,expected,flush=True)
