#!/usr/bin/env python3
import sys
import sympy as S

direct=len(sys.argv)>1 and sys.argv[1]=="direct"
x,r,t,y=S.symbols("x r t y")
D=429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
Dr=D.subs(x,r)
P,tail=S.div(D,x-r,x)
assert S.expand(tail-Dr)==0
S0=3432*x**7-11088*x**6+13860*x**5-8400*x**4+2520*x**3-336*x**2+14*x

def J(f):
    if direct:
        return S.expand(S.integrate(f.subs(x,t),(t,0,x)))
    return S.expand(sum(c*x**(k[0]+1)/(k[0]+1) for k,c in S.Poly(f,x).terms()))

def red(f):
    return S.rem(S.expand(f),Dr,r)

def inv(f):
    g=red(f)
    assert S.gcd(Dr,g)==1
    return S.invert(g,Dr,r)

def remP(f):
    p=S.Poly(S.rem(f,P,x),x)
    return S.expand(sum(red(p.nth(k))*x**k for k in range(5)))

K=J(x*P); K2=J(K)
Kr=red(K.subs(x,r)); pr=red(P.subs(x,r)); p0=red(P.subs(x,0))
vr=red(r*pr); sr=red(S0.subs(x,r))
delta=red(Kr*inv(vr))
a=red((red(K2.subs(x,r))-Kr**2*inv(vr))*inv(sr))
a0=red((red(J(P).subs(x,r))-delta*pr)*inv(p0))
quot,rem=S.div(P.subs(x,t)-P,t-x,t)
assert rem==0
if direct:
    integral=S.integrate(quot,(t,0,r))
else:
    integral=sum(c*r**(k[0]+1)/(k[0]+1) for k,c in S.Poly(quot,t).terms())
W=red(integral-a0*quot.subs(t,0)-delta*quot.subs(t,r))
H=K2-a*S0
Z=remP(-W*K)
B=remP(-W*H)
assert S.degree(Z,x)==4 and S.degree(B,x)<=4
# These symbolic coefficients are specialized as elements of Q[r]/D.
# Check denominators BEFORE substitution, not just after cancellation.
guards=[P,W,Z,B,delta,a,a0,vr,sr,p0]
def guard_den(p):
    for f in guards:
        for c in S.Poly(f,x,r,domain=S.QQ).coeffs():
            assert int(S.denom(c))%p!=0

def eval_mod(f,rr,p):
    poly=S.Poly(f,x)
    vals=[]
    for k in range(poly.degree()+1):
        c=poly.nth(k).subs(r,rr)
        n,d=S.fraction(c)
        assert int(d)%p!=0
        vals.append(int(n)*pow(int(d),-1,p)%p)
    return S.Poly(sum(c*x**k for k,c in enumerate(vals)),x,modulus=p)

def sylvester_mod(f,g,p):
    m,n=f.degree(),g.degree()
    M=[]
    for poly,count in [(f,n),(g,m)]:
        coeff=[int(c)%p for c in poly.all_coeffs()]
        for i in range(count):
            M.append([0]*i+coeff+[0]*(m+n-len(coeff)-i))
    det=1
    for i in range(m+n):
        pivot=next((k for k in range(i,m+n) if M[k][i]),None)
        if pivot is None: return 0
        if pivot!=i:
            M[i],M[pivot]=M[pivot],M[i]
            det=-det
        v=M[i][i]
        det=det*v%p
        vi=pow(v,-1,p)
        for j in range(i+1,m+n):
            a=M[j][i]*vi%p
            for k in range(i,m+n):
                M[j][k]=(M[j][k]-a*M[i][k])%p
    return det%p

for p in (1237,1361):
    guard_den(p)
    assert 429%p!=0
    roots=[rr for rr in range(p) if (429*rr**6-1287*rr**5+1485*rr**4-825*rr**3+225*rr**2-27*rr+1)%p==0]
    assert len(roots)==6
    lead=1; zdisc=1; pguard=1; gamma_prod=1
    for rr in roots:
        pm,zm,bm=[eval_mod(f,rr,p) for f in (P,Z,B)]
        assert pm.degree()==5 and zm.degree()==4 and bm.degree()<=4
        assert S.gcd(pm,zm).degree()==0 and S.gcd(zm,zm.diff()).degree()==0
        def resultant(f,g):
            return sylvester_mod(f,g,p) if direct else int(f.resultant(g))%p
        lead=lead*int(zm.LC())%p
        zdisc=zdisc*resultant(zm,zm.diff())%p
        pguard=pguard*resultant(zm,pm)%p
        # Res_x(Z,B+yP) has degree at most four in y. Evaluate five
        # NONZERO y's so that every second argument has full degree five.
        vals=[]
        for k in range(1,6):
            arg=bm+k*pm
            assert arg.degree()==5
            vals.append(resultant(zm,arg))
        q=0
        for k,v in zip(range(1,6),vals):
            den=1;ppoly=1
            for j in range(1,6):
                if j!=k:
                    den=den*(k-j)%p;ppoly*=y-j
            q+=v*pow(den,-1,p)*ppoly
        rq=S.Poly(q,y,modulus=p)
        assert rq.degree()==4 and S.gcd(rq,rq.diff()).degree()==0
        # Generic Sylvester helper accepts the common variable internally
        # only through coefficient lists, so y is harmless in direct mode.
        gamma_prod=gamma_prod*resultant(rq,rq.diff())%p
    assert lead*zdisc*pguard*gamma_prod%p!=0
    print("Split prime",p,"roles",roots,"guard products",lead,zdisc,pguard,gamma_prod)
print("PASS: all proper roles have quartic simple Z, coprime P, and four distinct resultant parameters.")
