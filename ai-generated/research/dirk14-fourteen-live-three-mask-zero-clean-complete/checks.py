import sys
from time import monotonic
import sympy as S

mode=sys.argv[1]
assert mode in ("standard","direct")
x,A,M,s,z=S.symbols("x A M s z")
F=S.Rational

def mk(*params):
    K=S.QQ.frac_field(*params) if params else S.QQ
    return lambda p:S.Poly(p,x,domain=K)

def eq(a,b=0):
    assert S.cancel(a-b)==0

def J(p):
    if mode=="standard":
        return S.Poly(sum(c*x**(i+1)/(i+1) for (i,),c in p.terms()),x,domain=p.domain)
    return S.Poly(S.integrate(p.as_expr(),(x,0,x)),x,domain=p.domain)

def mesh(live):
    if not live:
        P=mk(A,M);X=P(x);o=P(1)
        ad=A/2-M/14-F(19,7);bd=(-6*A+M+18)/7
        U=P(x**4+ad*x**3+bd*x*x+(-6*ad/5-6*bd/5-F(8,7))*x+2*ad/5+3*bd/10+F(3,7))
        N=P(sum(U.nth(j)*x**(j-k-1)/S.Integer(k+2) for j in range(1,5) for k in range(j)))
        W=P(x*(840*(M+8)-1680*(3*M+34)*x+8400*(M+18)*x*x-4200*(M+38)*x**3+58800*x**4)/(A*M))
        V=(X-o)*U
        if mode=="direct":
            assert W==X*(X-o)*(N*(X-o)).invert(U)
        hull=U
    else:
        P=mk(A,M,s);X=P(x);o=P(1)
        K4=(s-7)*(s-6)*(s-5)*(s-4)
        ad=(A*s-7*A-M-12*s+228)/(12*(s-7));bd=(A*s-6*A-M-12*s+108)/((s-7)*(s-6))
        cd=6*(-6*ad*(s-7)+bd*(s-7)*(s-6)+40)/((s-7)*(s-6)*(s-5))
        gd=6*(-8*ad*(s-7)+bd*(s-7)*(s-6)+60)/K4
        U=P(x**4+ad*x**3+bd*x*x+cd*x+gd);V=(X-o)*U
        n=lambda k:S.rf(2,k)/S.rf(2-s,k)
        N=P(sum(V.nth(j)*n(k)*x**(j-k-1) for j in range(1,6) for k in range(j)))
        Q=P(2*(M+12*s-48)+3*(s-4)*(M+12*s-68)*x+(s-5)*(s-4)*(M+12*s-108)*x*x
            +(s-6)*(s-5)*(s-4)*(M+12*s-228)*x**3/12-K4*x**4)
        W=(X*Q).mul_ground(K4*(s-3)/(A*M*s*(s-1)))
        if mode=="direct":
            assert W==X*N.invert(V)
        hull=V
    assert (N*W-X)%hull==P(0)
    assert W.eval(0)==0
    return P,X,o,U,V,N,W,hull

def donor_gate(live):
    P,X,o,U,V,N,W,hull=mesh(live)
    R=lambda p:(N*J(p).exquo(X))%hull
    f=X*V;Rf=R(f);RW=R(W);RXW=R(X*W)
    B=X*RW-RXW
    assert max(Rf.degree(),RW.degree(),RXW.degree())<=3
    if not live:
        eq(Rf.eval(1),-A*(14*A+7*M+16)/12348000)
        eq(B.eval(1),(7*M+16)/(210*M))
        eq(Rf.eval(1).subs(M,-F(16,7)),-A*A/882000)
        print("Dead own-fifth copy: Rf(1)=B(1)=0 contradicts guarded A.")
    # In a proper donor copy after fifth, the zero f0 commutator
    # gives a swap or a nonzero own diagonal r-1. In the latter
    # case B(r)=Rf(r)=0 and RW(r)=r-1. Clear only earned guards.
    pars=[A,M]+([s] if live else [])+[x]
    guard=A*M*x*(x-1)
    if live:
        guard*=S.prod(s-i for i in range(8))
    equations=[]
    for p in [U,Rf,B,RW-(X-o)]:
        num,den=S.fraction(S.cancel(p.as_expr()))
        # Every denominator factor must be a unit under our explicit guard.
        denp=S.Poly(den,*pars,domain=S.QQ)
        gd=S.Poly(guard,*pars,domain=S.QQ)
        for factor,power in S.factor_list(denp)[1]:
            assert gd.rem(factor).is_zero, factor
        equations.append(num)
    equations.append(z*guard-1)
    G=S.groebner(equations,z,*pars,order="grevlex",domain=S.QQ)
    assert list(G)==[1]
    print(("Live" if live else "Dead")+" proper donor copy: exact guarded rational Groebner basis [1].")

def own_fifth():
    P0,X0,o0,U0,V0,N0,W0,_=mesh(True)
    P=mk(A);X=P(x);o=P(1)
    U,V,N,W=[P(g.as_expr().subs({s:-1,M:20})) for g in (U0,V0,N0,W0)]
    f=X*V;m=(X-o)*W
    p=m%f
    assert p.degree()<=5 and p.eval(0)==p.eval(1)==0
    R=lambda g:(N*J(g).exquo(X))%V
    Rp=R(p)
    eq(Rp.as_expr(),-(x-1)*(A+9*x-8)/18)
    Bm=X*R(m)-R(X*m)
    q=(8-A)/9
    eq(Bm.eval(q),-(A-8)*(A+1)**2/10206)
    h=S.cancel(J(J(m)).eval(q)/Bm.eval(q))
    eq(J(p).eval(q)-h*Rp.eval(q),
       -280*(A-8)**2*(A+1)**2*(14*A*A-98*A+131)/531441)
    print("Live own-fifth with zero moving mark: genuine degree-five quadratic residual is nonzero under paid hull guards.")

donor_gate(False)
donor_gate(True)
own_fifth()
