"""Genuine ninth/tenth marked moments followed by two full characteristic-zero norm eliminations."""
import sympy as s
Z,R,X,T,k=s.symbols('z r x t k')
P=3*Z**2-15*Z+20
S5=lambda x: -(x*(Z-2)**2+Z*Z-7*Z+12)/P
L=lambda x: -(x-2)*(3*Z-8)/P
J=lambda p:s.integrate(s.expand(p),X)
K=X*(X-2)*(X-Z); Er=(X-1)*K; E=(X-R)*Er
names=(s.Integer(1),s.Integer(2),Z,R)
Ed=[s.cancel(E/(X-h)).subs(X,h) for h in names]
Wq=-Z**3*P/12;Ws=Z**2*(Z-1)*(3*Z-7)/3;Wp=-s.Rational(4,3);Vz=Z**2*(2-Z)
D=lambda x:S5(x)+(3+Z+R)/5
e=s.factor(s.solve(D(X),X)[0])
Wr=s.factor(-J(E).subs(X,R)/D(R)); C=s.factor(K.subs(X,R)**2/(2*(Wr-5*J(Er).subs(X,R))))
V=s.factor(R+R*(R-1)*(2*Z+1-3*R-5*C)); tap=s.factor(C/((R-2)*(R-Z)*V))
def profileU():
 M1=(R*R-V)/2;M2=(R**3-V)/3;M3=(R**4+V*(R-2))/4
 return s.factor(R**5-5*((Z+3)*M3-(3*Z+2)*M2+2*Z*M1)+V*(R*R+R-3))
Wu=profileU()
pool=[-1/(5*h)-(tap if i==3 else 0) for i,h in enumerate(Ed)]
A=(1+pool[0]-(R-2)*V*pool[3])/((Z-2)*Vz); B=(pool[0]+Vz*A+V*pool[3])/4
res=s.factor(A*Ws+pool[3]*Wu+(pool[1]-B)*Wp+(pool[2]-A)*Wq+tap*Wr-L(e))
core=max([f for f,m in s.factor_list(s.fraction(res)[0])[1]],key=lambda f:s.degree(f,Z))
d5=lambda x:132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
gt=s.factor(8*(2-e)*d5(Z*T)-Z**2*P*(Z-e)*d5(2*T))
gr=s.factor(2*R*(2-e)*d5(R*T)+3*(R-e)*Wr*d5(2*T))
from flint import fmpz_mpoly_ctx, fmpz_poly
cc=fmpz_mpoly_ctx.get(('k','r','z'),ordering='lex')
K0,F,Z0=cc.gens()
Dco=(-1,20,-120,300,-330,132)
P0=3*Z0**2-15*Z0+20; A=5*(Z0-2)**2;B=P0*F+3*Z0**3-11*Z0**2+10*Z0
def mpol(expr):
    pol=s.Poly(expr,R,Z)
    assert all(a.is_Integer for a in pol.coeffs())
    return cc.from_dict({(0,i,j):int(a) for (i,j),a in pol.terms()})
nwr,dwr=map(mpol,s.fraction(Wr))
cores=mpol(core)
assert cores.degrees()==(0,4,6) and s.cancel(s.fraction(res)[0]/core) in (1,-1)
assert s.cancel(e-(R*P+3*Z**3-11*Z**2+10*Z)/(5*(Z-2)**2))==0
def gate(j):
    # A^4 times the divided difference with one fixed nonzero scaled root removed.
    return sum((Dco[i]*K0**(i-1)*sum(B**(4-h)*A**h*j**h for h in range(i)) for i in range(1,6)),cc.constant(0))
a=8*gate(Z0)-Z0**2*P0*gate(2)
b=2*F*dwr*gate(F)+3*nwr*gate(2)
f4=66*K0**4-132*K0**3+84*K0**2-18*K0+1
f1=2*K0-1
assert f1*f4==sum((c*K0**i for i,c in enumerate(Dco)),cc.constant(0))
def uz(poly):
    dd=poly.to_dict()
    assert all(i==j==0 for i,j,l in dd)
    return fmpz_poly([int(dd.get((0,0,n),0)) for n in range(poly.degrees()[2]+1)])
for v,deg in ((f1,1),(f4,4)):
    rs=[]
    for gateNo,g in enumerate((a,b)):
        norm=v.resultant(g,0)
        fac=norm.factor()[1]
        keep=[]
        for f,m in fac:
            if f in (Z0-2,2-Z0,F,-F,F-2,2-F):
                assert m==deg
            else:
                assert m==1
                keep.append(f)
        assert len(keep)==1
        q0=keep[0]
        assert q0.degrees()==(0,(4,8)[gateNo]*deg,15*deg)
        rr=uz(cores.resultant(q0,1))
        assert rr.degree()==(72,93)[gateNo]*deg
        rs.append(rr)
    h=rs[0].gcd(rs[1])
    qz=fmpz_poly([20,-15,3]);zz=fmpz_poly([0,1])
    want=(zz**4*(zz-2)**8*qz**4)**deg
    assert h.degree()==want.degree() and (h%want).is_zero()
print("General tenth contrast: exact bidegree (4,6) raw moment obstruction.")
print("Fixed-node norms: exact characteristic-zero projection degrees 72/93 and 288/372.")
print("Both final gcds have only z=0, z=2 and 3z^2-15z+20 factors.")
