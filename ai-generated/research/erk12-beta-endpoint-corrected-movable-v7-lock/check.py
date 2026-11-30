"""Exact moment elimination for the normalized second/third receiver law."""
import sympy as S
a,b,t=S.symbols('a b t')
I=S.Rational


def emitted(z0,z1):
    z=list(map(S.sympify,[z0,z1]))
    for j in range(4):
        z.append(S.factor((sum(z[:j+1])/((j+1)*(j+2))-z[j+1]*(a+I(1,j+2)))/b))
    u=[S.factor((sum(z[1:j+2])-(j+1)*z[j+2])/((j+1)*(j+2)))for j in range(4)]
    D=S.factor(z[1]*z[3]-z[2]**2)
    e=S.factor((u[0]*z[3]-u[1]*z[2])/D)
    f=S.factor((z[1]*u[1]-z[2]*u[0])/D)
    P,Q=(S.numer(S.factor(e*z[j+1]+f*z[j+2]-u[j]))for j in (2,3))
    return z,D,e,f,P,Q


def scaled(v,w):
    q=S.cancel(v/w)
    assert q.is_Rational and q!=0, (v,w,q)


def regular():
    z,D,e,f,P,Q=emitted(1,t)
    scaled(S.resultant(P,Q,t),b**10*(a+1)**2*(a+b)**10)
    assert S.cancel(D.subs(a,-1).subs(t,-1))==0
    R,T=(S.cancel(v.subs(a,-1)/(t+1))for v in (P,Q))
    assert all(S.Poly(x,t,b)for x in (R,T))
    scaled(S.resultant(R,T,t),b**2*(b-1)**10)
    scaled(S.gcd(P.subs({a:-1,b:1}),Q.subs({a:-1,b:1})),(t-1)**2*(t+1))
    assert all(S.cancel(D.subs({a:-1,b:1,t:u}))==0 for u in (1,-1))
    assert S.cancel(D.subs(b,-a).subs(t,1))==0
    R,T=(S.cancel(v.subs(b,-a)/((2*a-1)*(t-1)**2))for v in (P,Q))
    assert all(S.Poly(x,t,a)for x in (R,T))
    scaled(S.resultant(R,T,t),(a+1)**2*(2*a-1)*(3*a-1))
    scaled(S.gcd(P.subs({a:I(1,3),b:-I(1,3)}),Q.subs({a:I(1,3),b:-I(1,3)})),(t-1)**3)
    sub={a:I(1,2),b:-I(1,2)}
    assert all(S.cancel(z[j].subs(sub)-(1+j*(t-1)))==0 for j in range(6))
    assert S.cancel(e.subs(sub))==I(1,2) and S.cancel(f.subs(sub))==-I(1,2)
    print('Live zeroth moment: only a=1/2, b=-1/2 yields live quadratic slopes; third root is one.')


def zeroth_zero():
    z,D,e,f,P,Q=emitted(0,1)
    scaled(S.resultant(P,Q,a),b**13*(2*b+1)**3)
    p=S.gcd(P.subs(b,-I(1,2)),Q.subs(b,-I(1,2)))
    fac=S.factor_list(p,a)[1]
    assert len(fac)==1; scaled(fac[0][0],2*a-1)
    sub={a:I(1,2),b:-I(1,2)}
    assert D.subs(sub)==-1 and S.cancel(e.subs(sub))==I(1,2) and S.cancel(f.subs(sub))==-I(1,2)
    print('Zero zeroth moment, live slope and live pivot: same endpoint-one collision.')


def slope_zero():
    z=[S.S(1)]
    for j in range(4):
        z.append(S.factor(sum(z[:j+1])/((j+1)*((j+2)*a+1))))
        assert sum(v.subs(a,-I(1,j+2))for v in z[:j+1])==(j+1)**2
    D=S.factor(z[1]*z[3]-z[2]**2)
    assert S.cancel(D-2*a*a*(a+1)/((2*a+1)**2*(3*a+1)**2*(4*a+1)))==0
    for j in (0,1):
        u=(sum(z[1:j+2])-(j+1)*z[j+2])/((j+1)*(j+2))
        assert S.cancel(u-a/(a+1)*z[j+2])==0
    assert [v.subs(a,-1)for v in z]==[1,-1,0,0,0]
    for m in (1,2,3):
        ZZ=[S.S(0)]*m+[S.S(1)]
        for j in range(m-1,4):
            if j+1==m:continue
            ZZ.append(S.cancel(sum(ZZ[:j+1])/((j+1)*(1-I(j+2,m+1)))))
        assert ZZ[m+1]==-1
        if m==1:assert ZZ[m+2]==0
        k0,k1=(0,1)if m==1 else (m-2,m-1)
        eq=[]
        for j in (k0,k1):
            eq.append((S.S(0)*ZZ[j+1]-I(1,m)*ZZ[j+2])-(sum(ZZ[1:j+2])-(j+1)*ZZ[j+2])/((j+1)*(j+2)))
        assert eq==[0,0]
        assert ZZ[k0+1]*ZZ[k1+2]-ZZ[k0+2]*ZZ[k1+1]
    print('Zero slope, regular and first three zero-moment resonances: third quotient has only the second clock as root.')


def endpoint_test():
    x,r,t0=S.symbols('x r t0');T1=(1-x)*(1+2*x)/6;T0=(1-x)/2
    assert S.expand((T1-r*T0).subs(x,r)-(1-r)**2/6)==0
    print('Late zero-moment resonance fails the first-gate evaluation at r unless r=1.')

if __name__=='__main__':regular();zeroth_zero();slope_zero();endpoint_test()
