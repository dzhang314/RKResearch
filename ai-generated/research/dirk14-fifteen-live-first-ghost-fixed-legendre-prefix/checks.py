import sympy as S
from math import comb,isqrt
from sys import argv
mode=argv[1]
assert mode in ('standard','direct')
x,a,r,s=S.symbols('x a r s')
H=sum((-1)**(7-i)*comb(7,i)*comb(7+i,i)*x**i for i in range(8))
U=x**4+a*x**3-(120*a+150)*x*x/70+(60*a+100)*x/70-(8*a+15)/70
N=(210*x**3+(210*a+140)*x*x-(220*a+345)*x+45*a+84)/420
assert all(S.integrate(x**(1+k)*U,(x,0,1))==0 for k in range(3))
y=S.symbols('y')
assert S.expand(S.integrate(y*S.cancel((U.subs(x,y)-U)/(y-x)),(y,0,1))-N)==0
K=S.QQ.frac_field(a,r)
P=lambda f:S.Poly(S.cancel(f),x,domain=K)
u=P(U)
if mode=='standard':
    inv=-P((U-U.subs(x,0))/x).mul_ground(1/U.subs(x,0))
else:
    inv=P(x).invert(u)
assert (P(x)*inv)%u==P(1)
D=(P(N*H.subs(x,r*x))*inv)%u
q=13728*r**6-44352*r**5+55440*r**4-33600*r**3+10080*r*r-1344*r+52
target=-((a+S.Rational(15,8))*q-S.Rational(1,2))/(4*(16*a+30))
num=S.fraction(S.cancel(D.nth(3)-target))[0]
assert S.rem(num,H.subs(x,r),r)==0
print('Dead fifth: monic Jacobi quartic, donor numerator, cubic denominator coefficient and unique a=−15/8+1/(2P(r)) exact.')
def ev(f,z,p):return sum(c*pow(z,k,p) for k,c in enumerate(f))%p
def mul(f,g,p):
    out=[0]*(len(f)+len(g)-1)
    for i,aa in enumerate(f):
        for j,bb in enumerate(g):
            out[i+j]=(out[i+j]+aa*bb)%p
    return out
def rem(f,u,p):
    f=f[:]
    for i in range(len(f)-1,len(u)-2,-1):
        v=f[i]
        for j,c in enumerate(u): f[i-len(u)+1+j]=(f[i-len(u)+1+j]-v*c)%p
    return (f+[0]*len(u))[:len(u)-1]
Hc=[int(S.Poly(H,x).nth(i)) for i in range(8)]
qc=[int(S.Poly(q,r).nth(i)) for i in range(7)]
for pp,expected in [(643,[263,288,357,80,578,248,92]),(673,[261,354,557,158,613,202,132])]:
    assert all(pp%i for i in range(2,isqrt(pp)+1))
    assert Hc[-1]%pp and 70*420*8%pp
    rr=[z for z in range(pp) if ev(Hc,z,pp)==0]
    assert len(rr)==7 and all(rr)
    coeff=[]
    for z in rr:
        qz=ev(qc,z,pp); assert qz
        av=(-15*pow(8,-1,pp)+pow(2*qz,-1,pp))%pp
        uc=[(-8*av-15)*pow(70,-1,pp)%pp,(60*av+100)*pow(70,-1,pp)%pp,
            (-120*av-150)*pow(70,-1,pp)%pp,av,1]
        nc=[(45*av+84)*pow(420,-1,pp)%pp,(-220*av-345)*pow(420,-1,pp)%pp,
            (210*av+140)*pow(420,-1,pp)%pp,210*pow(420,-1,pp)%pp]
        assert uc[0]
        Z=[v*pow(z,i,pp)%pp for i,v in enumerate(Hc)]
        if mode=='standard':
            xi=[-v*pow(uc[0],-1,pp)%pp for v in uc[1:]]
            assert rem([0]+xi,uc,pp)==[1,0,0,0]
            R=rem(mul(mul(nc,Z,pp),xi,pp),uc,pp)
        else:
            fp=lambda v:S.Poly(sum(c*x**i for i,c in enumerate(v)),x,modulus=pp)
            Up=fp(uc)
            Rp=(fp(nc)*fp(Z)*fp([0,1]).invert(Up))%Up
            R=[int(Rp.nth(i))%pp for i in range(4)]
        assert R[3]==0 and R[2]!=0
        coeff.append(R[2])
    assert coeff==expected
    print(f'Prime {pp}: all seven guarded quadratic coefficients nonzero: {coeff}')
# Generic live-prefix moments and reciprocal moment identity.
m=lambda j:S.rf(2,j)/S.rf(2-s,j)
n=lambda j:S.rf(2,j)/S.rf(1-s,j)
gram=S.Matrix([[m(i+j) for j in range(3)]for i in range(3)])
assert S.cancel(gram.det()-24*s*s*(s-1)/((s-5)*(s-4)**2*(s-3)**3*(s-2)**3))==0
l=(s-7)*a
b=12*(l-10)/((s-7)*(s-6))
c=12*(3*l-40)/((s-7)*(s-6)*(s-5))
g=24*(l-15)/((s-7)*(s-6)*(s-5)*(s-4))
coeff=[g,c,b,a,1]
assert all(S.cancel(sum(v*m(j+k) for j,v in enumerate(coeff)))==0 for k in range(3))
V=S.Poly((x-1)*sum(v*x**j for j,v in enumerate(coeff)),x)
neg=-sum(V.nth(j)*n(j-1)for j in range(1,6))/V.nth(0)
assert S.cancel(neg+s*(3*a*s**2-34*a*s+91*a-44*s+196)/(4*(s-3)*(a*s-7*a-15)))==0
F=S.symbols('F')
lin=4*(s-3)*(a*(s-7)-15)*F+s*(3*a*s*s-34*a*s+91*a-44*s+196)
assert S.factor(S.expand(lin).coeff(a)-(s-7)*(4*(s-3)*F+s*(3*s-13)))==0
assert S.cancel(lin.subs(a,0).subs(F,-s*(3*s-13)/(4*(s-3)))-s*(s+1))==0
sol=(60*(s-3)*F+s*(44*s-196))/((s-7)*(4*(s-3)*F+s*(3*s-13)))
assert S.cancel(lin.subs(a,sol))==0
print('Live fifth: nondegenerate four-node Gram, exact negative moment, linear quartic coefficient and all guards verified.')
