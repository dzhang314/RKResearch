"""Exact first actual shared t constraints for the rational independent clean prefix."""
import sympy as S
Q=S.Rational
Y,t,h=S.symbols("Y t h")
p,s,u=Q(1),Q(1,2),Q(2,3)

def check_prefix(tau,g,k,beta,expected):
    D=lambda x:x*(x-1)
    I=lambda x:x**3/3-x*x/2
    P=lambda x:x*x/2-x**4/4
    G=lambda x:x**3-x
    di=[I(p)-g*D(s)-k*D(u),I(s),I(u)-beta*D(s)]
    Pi=[P(p)+g*G(s)+k*G(u),P(s),P(u)+beta*G(s)]
    assert tuple(di)==expected
    Z=[p,s,u]
    it=lambda f,x:S.cancel(sum(c*x**(j+1)/(j+1)for (j,),c in S.Poly(f,Y).terms()))
    PP=S.prod(Y-x for x in (0,tau,*Z))
    C=[S.cancel(PP/(Y-x))for x in Z]
    A=[PP,Y*PP,di[1]*C[1]/(tau-s)-di[0]*C[0]/(tau-p),di[2]*C[2]/(tau-u)-di[0]*C[0]/(tau-p)]
    M=S.Matrix([[it(y*Y**j,tau)for j in range(6)]for y in A])
    assert M[:,:4].det()!=0
    v=M[:,:4].inv()*(-M[:,4]*h-M[:,5])
    Q5=S.expand(Y**5+h*Y**4+sum(v[j]*Y**j for j in range(4)))
    q0=Q5.subs(h,0);q1=S.diff(Q5,h)
    assert S.gcd(q0,q1)==1
    print('actual nodal quotient projection denominator is live at any honest new t')
    ht=S.cancel(-q0.subs(Y,t)/q1.subs(Y,t))
    Q4,rem=S.div(Q5.subs(h,ht),Y-t,Y);assert rem==0
    CSp=[it(C[j]*(Y-t)*Q4,tau)for j in range(3)]
    Ct=it(PP*Q4,tau)
    dt=S.cancel(di[0]*CSp[0]*(tau-t)/(Ct*(tau-p)))
    Pt=S.cancel((Pi[0]*CSp[0]*(s-t)+Pi[1]*CSp[1]*(t-p))/(Ct*(s-p)))
    tg=S.Matrix([[D(s),D(u)],[G(s),G(u)]]).inv()*S.Matrix([I(t)-dt,t**4/4-t*t/2+Pt])
    tg=[S.factor(v)for v in tg]
    actA,actB=di[0]+Q(1,6),-(Pi[0]-Q(1,4))
    phis=[S.factor(Pi[i]*actA+di[i]*actB)for i in range(3)]+[S.factor(Pt*actA+dt*actB)]
    assert phis[0]==actA/4-actB/6
    LL=[S.prod((t-y)/(x-y)for y in Z if y!=x)for x in Z]
    def check(f,sr,ur):
        pZ=it(f,p);sZ=it(f,s);uZ=it(f,u);tZ=it(f,t)
        Ts=[-pZ+g*sr+k*ur,-sZ,-uZ+beta*sr]
        Tt=-tZ+tg[0]*sr+tg[1]*ur
        return S.cancel(Ct*Tt-sum(a*b*c for a,b,c in zip(CSp,LL,Ts)))
    B0=Y*(Y-p)*(Y-t)
    assert check(B0,B0.subs(Y,s),B0.subs(Y,u))==0
    B1=Y*B0
    m1=check(B1,B1.subs(Y,s),B1.subs(Y,u))
    f0=Y*((phis[0]/p)*(Y-t)/(p-t)+(phis[3]/t)*(Y-p)/(t-p))
    assert S.cancel(f0.subs(Y,p)-phis[0])==S.cancel(f0.subs(Y,t)-phis[3])==0
    m2=check(f0,S.cancel(f0.subs(Y,s)-phis[1]),S.cancel(f0.subs(Y,u)-phis[2]))
    n1,d1=S.fraction(m1);n2,d2=S.fraction(m2)
    print('first B/YB and exposed joint-null degrees',S.degree(n1,t),S.degree(n2,t))
    common=S.Poly(S.gcd(n1,n2),t)
    assert common.monic()==S.Poly((t-1)*(t-S.Rational(1,2))*(t-S.Rational(2,3)),t).monic()
    print('exact common factor: only three original p,s,u collisions; no live t in the whole fixed-prefix mesh family')
    assert all(sorted(S.degree(f,t)for f,m in S.factor_list(num,t)[1])==[1,1,1,4] for num in (n1,n2))

for tau,g,k,beta,expected in [
    (Q(59,3),Q(976,3411),Q(585,1516),Q(56,135),(-Q(32,3411),-Q(1,12),-Q(8,405))),
    (-Q(3),Q(8,49),-Q(81,196),-Q(8,243),(-Q(32,147),-Q(1,12),-Q(32,243)))]:
    print("true local physical horizon",tau)
    check_prefix(tau,g,k,beta,expected)
