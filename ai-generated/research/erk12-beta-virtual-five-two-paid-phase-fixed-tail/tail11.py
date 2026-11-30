"""Necessary genuine first-Beta11 tail gates on the regular two-mode signed chart."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-beta-virtual-five-two-paid-phase-nine"))
from base9 import F,FP,FQ,alg,Q,POLE,E,X0,HP,s,pol,mul,nod,dot,sol,bracket
from gate import T,interp,polyfit,add
J=HP[1:]
D=mul(mul([-POLE,1],[1,-1]),[-X0,1])
BT=Q(49,50); TAIL=Q(19,20)
CP3=[-492777300578347508629,4903198539302538484128,-11681629517068932795619,7560697738572395095970]
def R0(x):return pol(J,x)/pol(D,x)
COEF=-T(0,TAIL)/R0(TAIL)
def R(x):return COEF*R0(x)
def trim(f):
    f=list(f)
    while f and not f[-1]:f.pop()
    return f
def mP(a,b):
    return [b*x for x in a]
def Tpol(j):return [Q(1,(j+1)*(j+2))]*(j+1)+[-Q(1,j+2)]
def gdiv(a,b):
    a=trim(a);b=trim(b)
    d=[F(0)]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        i=len(a)-len(b);d[i]=a[-1]/b[-1]
        for j,x in enumerate(b):a[i+j]-=d[i]*x
        a=trim(a)
    return trim(d),a
def third_polynomial():
    x=s.Symbol('X')
    j=sum(s.Rational(u)*x**i for i,u in enumerate(J))
    d=sum(s.Rational(u)*x**i for i,u in enumerate(D))
    r=s.Rational(COEF)*j/d
    b,t=s.Rational(BT),s.Rational(TAIL)
    rb,rt=r.subs(x,b),r.subs(x,t)
    u=s.Poly.from_list(list(reversed(list(map(s.Rational,Tpol(0))))),gens=x).as_expr()
    v=s.Poly.from_list(list(reversed(list(map(s.Rational,Tpol(1))))),gens=x).as_expr()
    L=s.interpolate([(t,-v.subs(x,t)/rt),(b,(t*(u.subs(x,b)+rb)-v.subs(x,b))/rb)],x)
    P=s.interpolate([(t,0),(b,rt*(u.subs(x,b)+rb)/rb)],x)
    U=u+r;V=v+r*L
    eq=s.cancel(rt*U+(rb-rt)*(t*U-V)/(t-b)-r*P)
    n,d=s.fraction(eq)
    can=s.Poly(sum(v*x**i for i,v in enumerate(CP3)),x)
    assert s.Poly(n,x).monic()==s.Poly(can.as_expr()*(x-b)*(x-t),x).monic()
    assert can.is_irreducible
    for l,h in [('1472/10000','1473/10000'),('4850/10000','4851/10000'),('9128/10000','9129/10000')]:
        z=bracket(CP3,Q(l),Q(h))
        print('Separated third-last branch:',z.show())
    return can

def fourth():
    third_polynomial()
    alg.MOD=FP([FQ(a,CP3[-1])for a in CP3])
    a,b,t=F(FP([0,1])),F(BT),F(TAIL)
    D3=[a,b,t];rr=list(map(R,D3));ra,rb,rt=rr
    assert all(rr) and not pol(CP3,a)
    L=interp(t,b,-T(1,t)/rt,(t*(T(0,b)+rb)-T(1,b))/rb)
    P=interp(t,b,F(0),rt*(T(0,b)+rb)/rb)
    r=T(0,a)+ra
    r1=T(1,a)+ra*pol(L,a)
    ub=(t*r-r1)/(t-b);ut=r-ub
    assert ub*rb+ut*rt==ra*pol(P,a)
    v=[[F(0),ub,ut],[F(0),F(0),T(0,b)+rb],[F(0)]*3]
    # Target polynomial from the three existing physical columns.
    w=[[F(1)]*3,D3,rr]
    Wp=[u*u for u in D3];Ws=[u*z for u,z in zip(rr,D3,strict=True)]
    p2=polyfit(D3,[(dot(Wp,u)-T(2,x))/r for x,r,u in zip(D3,rr,v,strict=True)])
    s1=polyfit(D3,[dot(Ws,u)/r for r,u in zip(rr,v,strict=True)])
    M=list(map(list,zip(*w,strict=True)))
    nodal=nod(D3)
    def g(K,pol0,is_p):
        c=sol(M,K);assert all(dot(w,c)==m for w,m in zip(M,K,strict=True))
        p=add(mP(Tpol(0),c[0]),mP(Tpol(1),c[1]))
        if is_p:p=add(p,mP(Tpol(2),-1))
        q=add([c[0]],add(mP(L,c[1]),add(mP(P,c[2]),mP(pol0,-1))))
        n=add(mul(D,p),mP(mul(J,q),COEF))
        a,r=gdiv(n,nodal);assert not r and len(a)==4
        return a
    gp,gs=g(Wp,p2,True),g(Ws,s1,False)
    G=alg.pgcd(gp,gs)
    assert G==[F(1)]
    print('Fourth-last pC^2 and SC necessary cubics: exact gcd 1 in the irreducible third-clock cubic field.')
    print('All three real third-clock branches excluded at a fourth distinct ordinary live site.')
if __name__=='__main__':fourth()
