"""Actual Boole onset and exact two-normal three-pair scalar elimination."""
from fractions import Fraction as F
from sympy import symbols,Rational as Q,Poly,QQ,integrate,cancel,expand

def exact_onset():
    a,b=F(2),F(3)
    h_a,h_b=a**3/6,b**3/6
    clocks=[F(0),a,b,F(1,4),F(1,2),F(3,4),F(1)]
    ss=[F(0),a*h_a/2,b*h_b/2,F(1),F(-16,3),F(1),F(0)]
    H=[F(0),h_a,h_b,F(0),F(0),F(0),F(0)]
    rows=[[F(0)],[a/2,a/2],[b/2,F(0),b/2]]
    for i in (3,4,5):
        v=clocks[i];s=ss[i]
        m,n=a*(a-v),b*(b-v)
        det=h_a*n-h_b*m
        assert det==-6+5*v and det
        va=(s*n+h_b*v**3/6)/det
        vb=(-h_a*v**3/6-s*m)/det
        d=(v*v/2-a*va-b*vb)/v
        rows.append([v-va-vb-d,va,vb,*[F(0)]*(i-3),d])
    rows.append([F(7,90),F(0),F(0),F(32,90),F(12,90),F(32,90),F(7,90)])
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    for i,r in enumerate(rows):
        assert len(r)==i+1
        assert dot(r,H)==ss[i]
        for j in range(3):
            val=H[i]if j==2 else 0
            assert dot(r,[v**j for v in clocks])-clocks[i]**(j+1)/(j+1)==val
    for j in range(6):assert dot(rows[-1],[v**j for v in clocks])==F(1,j+1)
    assert dot(rows[-1],ss)==dot(rows[-1],[v*s for v,s in zip(clocks,ss)])==0
    assert dot(rows[-1],[v*v*s for v,s in zip(clocks,ss)])==F(2,45)
    print("Seven exact causal reverse rows of the Boole onset; both actual pure marks paid and the next X² mark live.")

def continuations():
    t,u,y,S,P,j=symbols("t u y S P j")
    J=lambda f,v:integrate(f,(t,0,v))
    C=t*(t-1)*(t**3-S*t*t+P*t-(Q(1,5)-3*S/10+P/2))
    assert expand(J(C,1))==0
    q2=t*t+(u-S)*t+u*u-S*u+P
    p=t*(t-1)*q2
    F=J((t-y)*p,y)-j*(u-y)*J(p,1)
    D=QQ.frac_field(S,P,y,j)
    rem=Poly(F,u,domain=D).rem(Poly(u**3-S*u*u+P*u-(Q(1,5)-3*S/10+P/2),u,domain=D))
    assert expand(rem.nth(2)+(2*j*y-j+y**4-2*y**3)/12)==0
    assert rem.nth(2).subs(y,Q(1,2))==Q(1,64)
    mult=y**3*(2-y)/(2*y-1)
    assert cancel(rem.nth(1).subs(j,mult)+y**3*(y-1)**3/(10*(2*y-1)))==0
    c=t*(t-1)*(t-y)
    assert expand(J(c,1)*J(t*c,y)-J(t*c,1)*J(c,y)+y**3*(y-1)**3/120)==0
    print("Exact no-return cardinal gate and unequal-return primitive determinant both have only collisions.")

if __name__=="__main__":
    exact_onset()
    continuations()
