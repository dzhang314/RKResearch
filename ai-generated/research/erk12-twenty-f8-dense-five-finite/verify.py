"""Exact one-place nonidentity of asymmetric S-plane mesh norm, without splitting nodes."""
import sympy as S
Q=S.Rational
l,t,X=S.symbols("l t X")
G=lambda x:x**5-5*x**4/2+25*x**3/11-10*x*x/11+5*x/33-Q(1,132)
H=lambda x:x**4-2*x**3+4*x*x/3-x/3+Q(1,42)
A=-t**2*(t-l)**2*(2*l*t-3*l-4*t+5)/(l-1)**3
B=-t**2*(t-1)**2*(-5*l*l+4*l*t+3*l-2*t)/(l**3*(l-1)**3)
nu=l**3*(6*l*l-15*l+10)
expr=S.cancel((nu*(G(t)-G(l)*B)-G(l)*A)/(t-l))
num=S.Poly(S.numer(expr),l,t,domain=S.QQ).clear_denoms()[1].primitive()[1]
assert (num.degree(l),num.degree(t))==(5,4) and num.is_irreducible
print("true first two S primitive: irreducible primitive (5,4)",flush=True)
Gco=S.Poly(G(X),X).all_coeffs()
Hco=S.Poly(H(X),X).all_coeffs()
def red(a,p):
 a=S.Rational(a);return int(a.p)*pow(int(a.q),-1,p)%p
def cert(p,z,y):
 f=S.Poly(num.as_expr().subs(l,z).subs(t,X),X,modulus=p)
 if f.degree()!=4 or f.eval(y) or not f.diff().eval(y):return
 node=lambda x:S.Poly(X-x,X,modulus=p)
 gp=S.Poly.from_list([red(c,p)for c in Gco],X,modulus=p)
 hp=S.Poly.from_list([red(c,p)for c in Hco],X,modulus=p)
 if not gp.eval(z) or not gp.eval(y):return
 df=lambda a,b:int(a)*pow(int(b)%p,-1,p)%p
 gh=df(hp.eval(z),gp.eval(z));uh=df(hp.eval(y),gp.eval(y))
 if gh==uh:return
 eps=df(y-z,gh-uh);shift=(z+eps*gh)%p
 N=node(shift)*gp+eps*hp
 if not N.eval(0) or not N.eval(1) or N.gcd(N.diff()).degree():return
 assert not N.eval(z) and not N.eval(y)
 M=S.Poly(N.as_expr().subs(X,1-X),X,modulus=p).exquo(node(1-z)*node(1-y))
 assert M.degree()==4 and M.LC()==1
 e1,e2,e3,e4=[int(M.nth(4-i))*(-1)**i%p for i in range(1,5)]
 nu0=z**3*(6*z*z-15*z+10)%p
 if not nu0:return
 tau=(-1-df(N.eval(0),N.eval(1))*(1-df(132*gp.eval(z),nu0)))%p
 # P is the unordered chosen pair sum; no nodal splitting is used.
 xp=S.Poly(X,X,modulus=p)
 Sch=e1-xp
 Bden=e1-2*xp
 W=e2-xp*Sch
 A0=e3-xp*W
 if not A0.eval(df(e1,2)):return
 U=A0*(W*Bden-A0)-e4*Bden**2
 if U.degree()!=6 or U.gcd(U.diff()).degree() or U.gcd(Bden).degree():return
 # Ring of the six pair choices. Q is a formal selected root of one quadratic.
 rem=lambda a:a.rem(U)
 mul=lambda a,b:rem(a*b)
 zero,one=S.Poly(0,X,modulus=p),S.Poly(1,X,modulus=p)
 co=lambda a:one*int(a)
 Inv=lambda a:S.invert(a,U)
 R=mul(A0,Inv(Bden))
 T=rem(W-R)
 def qm(A,B,S0,T0):
    a,b=A;c,d=B
    return (rem(a*c-T0*b*d),rem(a*d+b*c+S0*b*d))
 def norm(A,S0,T0):
    a,b=A;return rem(a*a+S0*a*b+T0*b*b)
 def qe(coeff,S0,T0):
    # Horner in the root of Q^2-S0 Q+T0, with descending coefficients.
    Z=(zero,zero)
    for u in coeff:
        v,w=qm(Z,(zero,one),S0,T0)
        Z=(rem(v+u),w)
    return Z
 def qi(v,S0,T0):
    a,b=v;i=Inv(norm(v,S0,T0))
    return (mul(i,a+b*S0),-mul(i,b))
 Gp=qe([co(a)for a in gp.all_coeffs()],xp,R)
 Gq=qe([co(a)for a in gp.all_coeffs()],Sch,T)
 if U.gcd(norm(Gp,xp,R)).degree() or U.gcd(norm(Gq,Sch,T)).degree():return
 Gpinv=qi(Gp,xp,R)
 vals=[]
 for j in (0,1):
    # h(X)=X(X-1)(X^2-PX+R)*X^j (descending raw coefficients).
    Hc=[one,-xp-one,R+xp,-R,zero]+[zero]*j
    Jc=[rem(c*df(1,5+j-k))for k,c in enumerate(Hc)]+[zero]
    V,I=qm(qe(Jc,xp,R),Gpinv,xp,R)
    W1=rem(sum(Jc,zero)*132+tau*V-I)
    Bq=qe(Jc,Sch,T)
    gprod=qm(Gq,(V,I),Sch,T)
    Vq=tuple(rem(v-w)for v,w in zip(Bq,gprod))
    vals.append((Vq,W1))
 Vq0,B0=vals[0];Vq1,B1=vals[1]
 C0,C1=(rem(v*B1-w*B0)for v,w in zip(Vq0,Vq1))
 Norm=norm((C0,C1),Sch,T)
 result=int(U.resultant(Norm))%p
 if result:
    assert (eps,shift,tau)==(17,85,87)
    assert [int(v)%p for v in U.all_coeffs()]==[1,48,53,2,68,21,24]
    print('one finite open place',p,z,y,'nodal eps shift tau',eps,shift,tau,
      'pair coefficients',[int(v)%p for v in U.all_coeffs()],
      'norm unit',result,flush=True)
    return result
assert cert(101,2,15)==11
from fractions import Fraction
def contact_row(t):
    t=Fraction(t)
    a=(12*t*t-45*t+40)/(15*(t-2)**2); b=2/t; v=t*a
    w=v**3*(3*v*v-15*v+20)/16
    return [a*(a-1)*a**j-w*b*(b-1)*b**j for j in range(4)]
D=S.Matrix([contact_row(t)for t in (Fraction(1,2),3,4,5)]).det()
assert D==Q(44884160323782064431049904,508947195424394805908203125)
print('actual head contact spans the four dual coordinates; determinant',D)
