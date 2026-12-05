import sympy as S
from sys import argv
from sympy.polys.matrices import DomainMatrix
mode=argv[1]
assert mode in ('standard','direct')
x,a,s,r=S.symbols('x a s r')
def J(P):
    ring=P.domain
    if mode=='standard':
        return S.Poly(sum(c*x**(i+1)/(i+1) for (i,),c in P.terms()),x,domain=ring)
    return S.Poly(S.integrate(P.as_expr(),(x,0,x)),x,domain=ring)
def mk(*params):
    ring=S.QQ.frac_field(*params) if params else S.QQ
    return lambda q:S.Poly(q,x,domain=ring)
def same(f,g):
    assert S.cancel(f-g)==0
def res(f,g):
    if mode=='standard':return f.resultant(g)
    m,n=f.degree(),g.degree()
    fc,gc=f.all_coeffs(),g.all_coeffs()
    rows=[([0]*i+fc+[0]*(n-1-i)) for i in range(n)]
    rows+= [([0]*i+gc+[0]*(m-1-i)) for i in range(m)]
    D=DomainMatrix.from_Matrix(S.Matrix(rows)).convert_to(f.domain).det()
    return f.domain.to_sympy(D)
P=mk(a);X=P(x);one=P(1)
U=P(x**4+a*x**3-(120*a+150)*x*x/70+(60*a+100)*x/70-(8*a+15)/70)
N=P((210*x**3+(210*a+140)*x*x-(220*a+345)*x+45*a+84)/420)
for k in range(3):same(J(X**(k+1)*U).eval(1),0)
N2=P(sum(U.nth(j)*x**(j-k-1)/S.Integer(k+2) for j in range(1,5)for k in range(j)))
assert N==N2
same(U.eval(0),-(8*a+15)/70);same(U.eval(1),(2*a+5)/70)
W=P(-1400*x*(x-1)*(2*x-1)*(7*x*x-7*x+1)/(2*a+5))
if mode=='direct':assert W==X*(X-one)*(N*(X-one)).invert(U)
assert W.eval(0)==W.eval(1)==0 and (N*W-X)%U==P(0)
R=lambda p:(N*J(p).exquo(X))%U
f=X*(X-one)*U
Rf,RW,RXW=map(R,(f,W,X*W))
assert max(q.degree() for q in (Rf,RW,RXW))<=2
for q in (f,W,X*W):assert J(q).eval(1)==0
same(RXW.eval(0),(8*a+15)/(126*(2*a+5)))
B=X*RW-RXW;G=J(J(W))
same(B.eval(1),S.Rational(1,126))
same(U.eval(S.Rational(1,2)),3*(2*a+5)/560)
assert G==P(-700*x**3*(x-1)**3*(2*x-1)/(3*(2*a+5)))
C=f*(J(W)*B-G*RW)*B-(J(f)*B-G*Rf)*(W*B-G)
assert C== (X**4*(X-one)**4*U**2).mul_ground(-250/(9*(2*a+5)**2))
print('Generic dead fifth: donor moments, guarded reciprocal, quadratic reads, sixth factor, and all repeat roots checked.')
P0=mk();X0=P0(x);o=P0(1)
U0=P0(U.as_expr().subs(a,-S.Rational(5,2)))
N0=P0(N.as_expr().subs(a,-S.Rational(5,2)))
assert U0==P0((x-1)*(2*x-1)*(7*x*x-7*x+1)/14)
W0=P0(280*x*(35*x**3-60*x*x+30*x-4))
assert (N0*W0-X0)%U0==P0(0)
if mode=='direct':assert W0==X0*N0.invert(U0)
f0=X0*U0;Pmark=(X0-o)*W0
R0=lambda p:(N0*J(p).exquo(X0))%U0
Rf0,RXf0,RP=map(R0,(f0,X0*f0,Pmark))
assert Rf0==P0((x-1)/70560)
assert RXf0==P0((x-1)*(9*x-1)/493920)
assert RP==P0(-(x-1)*(9*x-7)/18)
B0=X0*Rf0-RXf0;G0=J(J(f0))
C0=f0*(J(Pmark)*B0-G0*RP)*B0-(J(f0)*B0-G0*Rf0)*(X0-o)*(W0*B0-G0)
assert C0==P0(-x**4*(x-1)**6*(2*x-1)**2*(7*x*x-7*x+1)**2/2710632960)
print('A proper copy after fourth: endpoint hull, compensated scalar and mark, nonzero sixth-physical cross factor.')
P=mk(a,s);X=P(x);o=P(1)
l=(s-7)*a;K4=(s-7)*(s-6)*(s-5)*(s-4);K5=K4*(s-3)
U=P(x**4+a*x**3+12*(l-10)*x*x/((s-7)*(s-6))
    +12*(3*l-40)*x/((s-7)*(s-6)*(s-5))+24*(l-15)/K4)
V=(X-o)*U;f=X*V
mom=lambda k:S.rf(2,k)/S.rf(1-s,k)
N=P(sum(V.nth(j)*mom(k)*x**(j-k-1)for j in range(1,6)for k in range(j)))
Q=P(120+240*(s-4)*x+120*(s-5)*(s-4)*x*x+20*(s-6)*(s-5)*(s-4)*x**3+K4*x**4)
den=144*s*(s+1)*(l-20)
assert (N*Q.mul_ground(K5))%V==P(den)
W=X*Q.mul_ground(K5/den) if mode=='standard' else X*N.invert(V)
R=lambda p:(N*J(p).exquo(X))%V
Rf,RW,RXW=map(R,(f,W,X*W))
assert max(q.degree() for q in (Rf,RW,RXW))<=2
B=X*RW-RXW
same(B.eval(1),(s+2)*(s+3)/(42*(s-2)*(s-1)))
same(Rf.eval(1).subs(s,-3),-(a+2)**2/1058400)
same(RXW.eval(0),4*(l-15)/(21*(s-2)*(s-1)*(l-20)))
P1=mk(s)
G1=P1(J(J(X*Q)).exquo(X**3).as_expr())
F=J(f).as_expr();Uexpr=U.as_expr()
Tm=P1(S.cancel((S.diff(Uexpr,a)*F.subs(a,0)-Uexpr.subs(a,0)*S.diff(F,a))/x**3))
Tr=Tm%G1
assert G1.degree()==4 and Tr.degree()==3
same(G1.LC(),K4/42)
same(res(G1,Tr),7962624*s**6*(s-2)**4*(s+1)**4*(s+2)**2/(343*(s-7)**7*(s-6)**9*(s-5)**7*(s-4)**5))
P2=mk(a);X2=P2(x);o2=P2(1)
u=P2(Uexpr.subs(s,-2));v=(X2-o2)*u
g=P2(J(J(W)).as_expr().subs(s,-2));q=P2(18*x*x-20*x+5)
assert g==X2**3*(X2-o2)**2*q.mul_ground(210/(9*a+20))
same(u.eval(0),-(3*a+5)/42);same(u.eval(1),(3*a+7)/42)
assert P2(F.subs(s,-2))%q==P2(5*(3*a+5)*(1757*x-1058)/29760696)
assert q.eval(S.Rational(1058,1757))!=0
rf=P2(Rf.as_expr().subs(s,-2))
assert rf==P2((x-1)*(21*a*a+20*a*x+74*a+40*x+65)/740880)
same(res(u,rf),(3*a+5)**2*(3*a+7)**3*(343*(a+2)**4+46*(a+2)**2+3)/37963131553165998735360000)
same((RXW.eval(0)-RW.eval(0)).subs(s,-2),23*(3*a+5)/(42*(9*a+20)))
same(RW.eval(1).subs(s,-2),0)
same(J(X2*u).eval(1),(9*a+20)/2520)
print('Live fifth: exact proper-repeat resultant and endpoint guards; only the fifth clock at sigma=-2 survives.')
print('After that copy, no second label can repeat before sixth; explicit copied row and nonzero direct tap.')
# Local profile in the actual clean or dirty-pair fifteen-live chart.
G=S.Matrix(7,7,lambda i,j:S.Rational(1,i+j+2))
if mode=='standard':
    ker=(S.Matrix([x**i for i in range(7)]).T*G.inv()*S.Matrix([r**i for i in range(7)]))[0]
else:
    coeff=G.inv(method='DM')*S.Matrix([r**i for i in range(7)])
    ker=sum(c*x**i for i,c in enumerate(coeff))
hp=x*ker
g=S.integrate((r-x)*hp,(x,0,r))
Q10=S.Poly(61347*r**10-330330*r**9+778635*r**8-1055340*r**7+908325*r**6-517242*r**5
          +196790*r**4-49280*r**3+7770*r*r-700*r+28,r)
same(g,S.Rational(28,3)*r**3*(r-1)**2*Q10.as_expr())
if mode=='standard':assert Q10.count_roots(-S.oo,S.oo)==0
else:
    st=[S.Poly(p,r) for p in S.sturm(Q10.as_expr(),r)]
    signs=lambda e:[S.sign(p.LC())*e**p.degree() for p in st]
    var=lambda ss:sum(u!=v for u,v in zip(ss,ss[1:]))
    assert var(signs(1))==var(signs(-1))
assert Q10.eval(0)>0
same(S.integrate(hp,(x,0,1)),1)
print('Nonorigin local degree-seven kernel: exact J^2 factor, strictly positive degree-ten polynomial by Sturm, endpoint mass one.')
