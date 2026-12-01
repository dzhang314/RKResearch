"""Exact symbolic audit of the regular four-dirty actual old-bank incompatibility."""
import sympy as S
Q=S.Rational
l,n,m,z,u,v,w=S.symbols("l nu m z u v w")
A,B,C,D=S.symbols("A B C D")
def fact(x):return S.factor(S.cancel(x))
def zero(x):assert S.cancel(x)==0
def primitive_row(A,B,C,D,mu):
    return S.Matrix([[A,B,mu[2]/2],[B,C,mu[3]/3],[C,D,mu[4]/4]])
def gate(A,B,C,D,w,z):
    a,b,c=A*z-B,B*z-C,C*z-D
    return w*(2*a*c-3*b*b)+b*c

def old_early_factor():
    K=S.symbols("Y")
    def card(c,other):
        p=S.Poly(S.prod(K-j for j in other),K)
        return sum(x*p.nth(i)for i,x in enumerate([A,B,C,D]))/c
    H=[card(c,[a for a in [u,v,w,z] if a!=c])for c in [u,v,w]]
    He=S.symbols("H_u H_v H_w")
    d0=-u*u/2
    d1,d2=[d0*He[0]/h for h in He[1:]]
    t=(d1+v*v/2)/u
    E=(t*u*u-v**3/3)/d1;F=t*d0/d1
    Ew=2*u/3+(w-u)*(E-2*u/3)/(v-u)
    Fw=(w-u)*F/(v-u)
    M0=d2+w*w/2;M1=Ew*d2+w**3/3
    b=(M1-u*M0)/(v*(v-u));a=(M0-v*b)/u
    e1=H[1]*v; e2=H[2]*w
    expect=-u*w*(u-w)*(v-w)*gate(A,B,C,D,w,z)/(12*e1*e2)
    y=fact(a*d0+b*d1-Fw*d2)
    zero(fact(y.subs(dict(zip(He,H,strict=True))))-expect)
    print("Factored the actual old third-dirty Ld residual into one rational equation on w,z.",flush=True)

def affine_moments():
    mu=[(l**(i+1)-n)/(i+1)for i in range(5)]
    p,q,r=[mu[k]-mu[k+1]for k in (1,2,3)]
    Delta=fact(p*r-q*q)
    zero(p-2*q-l*l*(l-1)**2/2)
    solve_n=l*l*(9*l*l-20*l+12)
    zero((2*p-3*q).subs(n,solve_n))
    zero((p-2*r).subs(n,solve_n)-l*l*(l-1)**2*(4*l-3)/10)
    aa,bb=fact((r/6-q/12)/Delta),fact((p/12-q/6)/Delta)
    m1=fact((aa*mu[1]+bb*mu[2]-Q(1,2))/(aa+bb))
    N=3*l**5-5*l**4+(5*l-3)*n
    D0=24*l**5-75*l**4+80*l**3-30*l*l+n
    zero(m1-l*l*(l-1)*N/(2*D0))
    zero((aa+bb)*720*Delta+D0)
    vals=[fact(mu[i]-m1)for i in range(1,5)]
    zero(primitive_row(*vals,mu).det()-(l-1)*Delta*m1)
    # If a+b vanishes with the original equations, its only nonendpoint pair is here.
    ex={l:Q(3,4),n:Q(297,256)}
    assert solve_n.subs(l,Q(3,4))==ex[n]
    zero((aa+bb).subs(ex))
    mu_x=[q.subs(ex)for q in mu]
    xvals=[p-m for p in mu_x[1:]]
    zero(primitive_row(*xvals,mu_x).det()+81*m/2097152)
    zero(N.subs(ex))
    assert N.subs(l,Q(3,5))!=0
    print("Both affine degeneracies audited: Delta cannot vanish; a+b=0 has the unique guarded pair.")
    return mu,aa,bb,m1,N

def endpoint_cases(mu,aa,bb,m1,N):
    nf=l**4*(5-3*l)/(5*l-3)
    m0=[fact(v.subs(n,nf))for v in mu]
    A0,B0,C0,D0=m0[1:]
    dl=fact(A0*C0-B0*B0)
    zero(dl-2*l**6*(l-1)**4/(5*l-3)**2)
    ah,bh=map(fact,S.Matrix([[A0,B0],[B0,C0]]).inv()*S.Matrix([m0[2]/2,m0[3]/3]))
    zero(ah-l*(l+1)/(6*(l-1)**2))
    zero(bh-(l-3)*(3*l-1)/(12*(l-1)**2))
    assert ah.subs(l,3)!=0 and ah.subs(l,Q(1,3))!=0
    zk=fact(-ah/bh)
    zero(zk+2*l*(l+1)/((l-3)*(3*l-1)))
    g=S.Poly(gate(A0,B0,C0,D0,w,zk),w)
    L0=12*l**7*(l-1)**6/((l-3)*(3*l-1)*(5*l-3)**2)
    zero(g.as_expr()-L0*(w-zk))
    print("Literal endpoint last: m_lit,1=0 and exact true early Ld forces w=z.")
    late=mu[2]-2*mu[3]+mu[4]
    J=l**5/5-l**4/2+l**3/3
    zero(late-J+n/30)
    print("Literal endpoint second-last: the actual mL moments force nu=30 I_l S.")

def one_zero():
    Ku=D-C*(v+z)+B*v*z
    Kv=D-C*(u+z)+B*u*z
    du=-u*u/2
    kn,kv=S.symbols("Ku Kv")
    dv=du*(kn/u)/(kv/v)
    t=(dv+v*v/2)/u
    E=(t*u*u-v**3/3)/dv
    F=t*du/dv
    e0=2*u/3-u*(E-2*u/3)/(v-u)
    f0=-u*F/(v-u)
    b=(e0-u)/(v*(v-u));a=(1-v*b)/u
    d2=fact(a*du+b*dv-f0)
    zero(fact(d2.subs({kn:Ku,kv:Kv}))-v*gate(A,B,C,D,0,z)/(6*(Ku/u)*Kv))
    K1=D-C*(w+z)+B*w*z
    K2=D-C*(u+z)+B*u*z
    zero(u*K1+(2*w-3*u)*K2-(w-u)*(3*u*(B*z-C)-2*(C*z-D)))
    nu=l**4*(5-3*l)/(5*l-3)
    m=[fact((l**(j+1)-nu)/(j+1))for j in range(1,5)]
    zo=-2*l*(l+1)/((l-3)*(3*l-1))
    Pu,Pa=fact(m[1]*zo-m[2]),fact(m[2]*zo-m[3])
    zero(Pu+8*l**4*(l-1)**3/((l-3)*(3*l-1)*(5*l-3)))
    zero(2*Pa/(3*Pu)-(l+1)/4)
    g=lambda x:x**5-5*x**4/2+25*x**3/11-10*x*x/11+5*x/33-Q(1,132)
    h=lambda x:x**4-2*x**3+4*x*x/3-x/3+Q(1,42)
    E=fact(Q(44,7)*nu-132*(h(l)+Q(22,7)*g(l)))
    H=fact(132*l*g(l)-nu)
    assert S.factor(S.gcd(S.numer(E),S.numer(H)))==l*(l-1)
    ep=fact(H/E); c0=fact(l+ep*h(l)/g(l))
    N=lambda t:fact((t-c0)*g(t)+ep*h(t))
    U,Z=map(N,[(l+1)/4,zo])
    assert S.degree(S.numer(U),l)==15 and S.degree(S.numer(Z),l)==22
    assert S.gcd(S.numer(U),S.numer(Z))==1
    print("One nonliteral zero: second dirty uses exact mesh numerator gcd=1 (degrees 15/22); third dirty contradicts w=z.")

def main():
    old_early_factor()
    endpoint_cases(*affine_moments())
    one_zero()

if __name__=="__main__":
    main()
