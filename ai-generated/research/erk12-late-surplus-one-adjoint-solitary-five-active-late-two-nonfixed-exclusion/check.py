"""Exact repeated-profile slopes, two homogeneous moments, and terminal marker."""
from itertools import permutations
from functools import lru_cache
import sympy as s
from flint import nmod_poly as Mod
X,h,Y,a,phi,pi,v,chi,delta,kappa=s.symbols("X h Y a phi pi v chi delta kappa")
P=X**2*(X-2)/4;B=(X-2)*P;K0=-X**2*(6*X**2-23*X+21)/12
I=lambda f:s.integrate(f,X)
H=I(B);J=5*H/4
M=X*(X-1)*(X-2)*(X**2-phi*X+pi);N=X*M
def lift(F):
    T=s.cancel(F/X**2);k=K0/X**2
    d=s.factor(T.subs(X,2)/k.subs(X,2))
    e=s.factor((s.diff(T,X).subs(X,2)-d*s.diff(k,X).subs(X,2))/k.subs(X,2))
    D=d+e*(X-2);Q=s.cancel(4*(T-k*D)/(X-2)**2)
    assert s.Poly(Q,X).degree()<=2
    return s.factor(Q),s.factor(D)
def moment(F):
    p=s.Poly(F,X);t=p.nth
    assert p.degree()<=4 and t(0)==0
    return I(F)+(2*t(1)+s.Rational(4,3)*t(2)+(2-X)*t(3))*v+s.Rational(4,5)*t(4)*(chi-(s.Rational(4,3)+X**2-2)*v)
Fs=[K0,s.cancel(X*B-M/4)]
ys=[moment(Fs[0])+v,moment(Fs[1])-2*v/3]
err=[-(h+7)*delta/4,h*delta+M.subs(X,h)/4]
data={X:h,v:P.subs(X,h)+delta/(h-2),chi:K0.subs(X,h)-(h+7)*delta/4+5*kappa/4}
alphas=[];betas=[]
for F,y,e in zip(Fs,ys,err):
    V=s.factor(y.subs({v:P,chi:K0}))
    Q,D=lift(V)
    E=s.factor((y-(X-2)*v*Q-chi*D).subs(data,simultaneous=True))
    alpha=s.factor(E.subs(kappa,0)/delta)
    beta=s.factor(s.diff(E,kappa)+e/delta)
    assert s.cancel(E-alpha*delta-(beta-e/delta)*kappa)==0
    assert s.cancel(beta-(s.Poly(F,X).nth(4)+e/delta-5*D.subs(X,h)/4))==0
    alphas.append(alpha);betas.append(beta)
want_a=[h*(h-2)/4,(-h*phi+2*h+pi)/4]
want_b=[-3*(h-1)/2,h+(phi-6)/4+M.subs(X,h)/(4*delta)]
assert all(s.cancel(i-j)==0 for i,j in zip(alphas+betas,want_a+want_b))
d=4*h**3-5*h**2*phi-2*h**2+6*h*pi+4*h*phi-6*pi
cross=16*delta*(alphas[0]*betas[1]-alphas[1]*betas[0])
assert s.cancel(cross-d*delta-h*(h-2)*M.subs(X,h))==0
R=3*(h**4*(pi-2*phi+4)+h**3*(-6*pi+10*phi-20)+h**2*(14*pi-18*phi+36)-8*h*pi+4*pi)
Q,D=lift(N);at=(Q-(X+7)*D/4).subs(X,h)
NN=N.subs(X,h)+at*delta
rr=((s.Rational(5,4)*D.subs(X,h)*delta)-(betas[0]/alphas[0])*NN)/N.subs(X,h)
assert s.cancel(rr.subs(delta,-h*(h-2)*M.subs(X,h)/d)-R/(h*(h-2)*d))==0
print("Both true corrected primitive slopes (including the dirty-row difference) give the same delta/M and relative cubic-change formula.")
n=Y*(5*Y**2-24*Y+30);d0=2*(3*Y**2-15*Y+20)
assert s.cancel(I(X*B).subs(X,Y)/H.subs(X,Y)-n/d0)==0
G=h*(h-2)*d*B-R*H-h**2*(h-2)**2*M
def hom(f,numer,denom,degree):
    return s.Poly(sum(c*numer**i*denom**(degree-i) for (i,),c in s.Poly(f,h).terms()),X,Y,phi,pi).as_expr()
G=hom(G,n,d0,5);W=(d0*X-n)*B
assert s.cancel(G.subs({phi:2,pi:0})+4*n**2*(n-2*d0)**2*W)==0
assert s.cancel(M.subs({phi:2,pi:0})-4*(X-1)*B)==0
R1=s.Poly(I(G).subs(X,Y),phi,pi)
R2=s.Poly(W.subs(X,Y)*I(G).subs(X,a*Y)-G.subs(X,Y)*I(W).subs(X,a*Y),phi,pi)
guards=[Y**4*(Y**2-6*Y+10)**2*(3*Y**2-15*Y+20)/3,
        Y**7*a**2*(Y**2-6*Y+10)*(3*Y**2-15*Y+20)/3]
rows=[]
for f,g in zip([R1,R2],guards):
    assert f.total_degree()<=1
    row=[s.cancel(f.nth(i,j)/g) for i,j in [(1,0),(0,1),(0,0)]]
    assert all(s.Poly(x,Y,a).domain==s.QQ or s.Poly(x,Y,a).domain==s.ZZ for x in row)
    assert s.expand(row[2]+2*row[0])==0
    rows.append(row)
A1,B1,_=rows[0];A2,B2,_=rows[1]
assert s.Poly(A1,Y,domain=s.QQ).gcd(s.Poly(B1,Y,domain=s.QQ)).degree()==0
common=-s.Rational(3,32)*Y**2*(Y-2)**2*(a-1)**2*(5*Y**2-24*Y+30)**2*(n-2*d0)**2
candidate=s.Poly(s.cancel((A1*B2-B1*A2)/common),Y,a,domain=s.ZZ)
assert candidate.degree_list()==(10,2)
assert s.Poly(candidate.as_expr(),Y).LC()==375*a**2
for f in [Y**2-6*Y+10,3*Y**2-15*Y+20,5*Y**2-24*Y+30]:
    assert s.discriminant(f,Y)<0 and s.Poly(f,Y).LC()>0
print("Exact first-two-fixed moment determinant has the stated nonzero factors and integer residual bidegree (10,2), leading term 375*a^2; first-row gcd one.")
Gs=s.expand(A1*s.diff(G,pi)-B1*s.diff(G,phi))
Ms=s.expand((d0*X-n)*(A1*s.diff(M,pi)-B1*s.diff(M,phi)))
columns=[Gs,W,X*W,(d0*X-n)*J,Ms]
for p in (1321,10000019):
    assert s.isprime(p)
    xx=Mod([0,1],p);iv=lambda a:pow(int(a)%p,-1,p)
    cv=lambda a:int(s.numer(a))*iv(s.denom(a))%p
    def yp(f):return Mod([cv(c) for c in s.Poly(f,Y).all_coeffs()[::-1]],p)
    fixed=132*xx**5-330*xx**4+300*xx**3-120*xx**2+20*xx-1
    nodes=[1]+[int(b) for b,m in fixed.roots() if m==1]
    assert len(set(nodes))==6 and 0 not in nodes and fixed.degree()==5
    cols=[[yp(s.Poly(f,X).nth(i)) for i in range(1,7)] for f in columns]
    def detmod(mat,f):
        @lru_cache(None)
        def rec(i,mask):
            if i==6:return Mod([1],p)
            v=Mod([0],p);sign=1
            for j in range(6):
                if mask>>j&1:
                    v=(v+sign*mat[i][j]*rec(i+1,mask^(1<<j)))%f
                    sign=-sign
            return v
        return rec(0,63)
    count=0
    for w,z in permutations(nodes,2):
        a0=z*iv(w)%p
        f=yp(candidate.as_expr().subs(a,a0))
        assert f.degree()==10 and int(f[10])==375*a0*a0%p
        for g in [A1,B1,Y,d0,n,n-d0,n-2*d0,Y-2]:
            assert f.gcd(yp(g)).degree()==0
        marker=[-w*xx**5,20*w*w*xx**4,-120*w**3*xx**3,300*w**4*xx**2,-330*w**5*xx,Mod([132*w**6],p)]
        mat=[[co[i]%f for co in cols]+[marker[i]%f] for i in range(6)]
        assert f.gcd(detmod(mat,f)).degree()==0
        count+=1
    assert count==30
    print(f"{p}: all 30 ordered distinct positive fixed-node pairs preserve degree 10, all guards are units, and the six-column terminal determinant is a unit.")
print("Late first discrepancy with five active labels and two nonfixed exceptional fibres is impossible on the named original tableau chart.")
