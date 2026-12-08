#!/usr/bin/env python3
"""Exact origin-marker projection and new dense head-fit residual."""
import hashlib
from math import gcd,lcm
from flint import fmpq_mpoly_ctx,fmpq,nmod_poly
import sympy as sym

def need(v,label):
    if not bool(v): raise RuntimeError(label)
def divide(q,d,label):
    z,rem=divmod(q,d)
    need(rem==0,label)
    return z
def ipoly(q):
    ds=q.to_dict()
    n=len(q.degrees())
    need(all(all(x==0 for x in mon[1:]) for mon in ds),'univariate projection')
    arr=[ds.get((i,)+(0,)*(n-1),fmpq(0)) for i in range(q.degrees()[0]+1)]
    den=lcm(*[int(v.denominator) for v in arr])
    vv=[int(v.numerator)*(den//int(v.denominator)) for v in arr]
    cont=gcd(*vv);vv=[v//cont for v in vv]
    if vv[-1]<0:vv=[-v for v in vv]
    return vv
def digest(v):
    return hashlib.sha256(','.join(map(str,v)).encode()).hexdigest()

d5=[-1,20,-120,300,-330,132]
ctx=fmpq_mpoly_ctx.get(('r','s','t'),'lex')
r,s,t=ctx.gens()
M=r**3*(6*r*r-15*r+10)
L=r*(6*r*r-4*r*s-11*r+5*s+5)
J=(6*r*r-15*r+10)*s**3*(6*r*s*s-15*r*s+10*r-4*s**3+9*s*s-5*s)
P9=(6*r*r-4*r-4)*s*s+(-18*r**3+29*r*r-14*r+5)*s+18*r**3-33*r*r+15*r
N1=sum(d5[j]*(r**j-M)*t**j for j in range(6))/(r-1)
N2=sum(d5[j]*(s**j*L-J)*t**j for j in range(6))
A=N1.resultant(N2,'t')
need(tuple(A.degrees())==(35,30,0),'origin inner degree')
A=divide(A,(s-1)**5*(s-r)**5,'origin inner division')
B=A.resultant(P9,'s')
need(tuple(B.degrees())==(115,0,0),'origin projection degree')
B=divide(B,r**20*(r-1)**7*(2*r-3)**5*(6*r-5)**5*(9*r*r-23*r+15)**5,'origin outer division')
c,fac=B.factor()
prod=ctx.constant(c)
for v,m in fac: prod*=v**m
need(prod==B and len(fac)==1 and fac[0][1]==1,'one exact primitive factor')
a68=ipoly(fac[0][0])
need(len(a68)==69 and digest(a68)=='629a04818f020f090181fb26478226d69903e7e883b375d224e3b5bd7fd82654','origin primitive coefficient hash')
print('origin projection exact degrees (35,30),115; residual factor degree68')

def rabin(q,p):
    d=q.degree();x=nmod_poly([0,1],p)%q
    bad={d//k for k in sym.factorint(d)}
    y=x
    for j in range(1,d+1):
        y=y.pow_mod(p,q)
        if j in bad:need((y-x).gcd(q).degree()==0,'Rabin proper-factor veto')
    need(y==x,'Frobenius equality')
possible=set(range(69))
for p,ds in [(13,[1,2,4,5,9,47]),(19,[2,66]),(41,[8,17,43])]:
    q=nmod_poly(a68,p)
    need(q.degree()==68,'unit leader')
    c,fac=q.factor();prod=nmod_poly([c],p)
    for v,m in fac:
        need(m==1,'squarefree reduction');rabin(v,p);prod*=v
    need(prod==q and sorted(v.degree() for v,m in fac)==ds,'actual modular factors')
    sizes={0}
    for d in ds:sizes|={v+d for v in list(sizes)}
    possible&=sizes
need(possible=={0,68},'characteristic-zero irreducibility')
print('degree68 irreducible by certified factor degrees at 13,19,41')

def modq(v,p):
    return int(v.numerator)%p*pow(int(v.denominator)%p,-1,p)%p
def roots(q,degree=None):
    if degree is not None:need(q.degree()==degree,'full degree')
    p=q.modulus();c,fac=q.factor();prod=nmod_poly([c],p);out=[]
    for v,m in fac:
        need(v.degree()==1 and m==1,'entire simple split')
        prod*=v
        out.append((-int(v[0])*pow(int(v[1]),-1,p))%p)
    need(prod==q and len(out)==q.degree(),'complete split')
    return sorted(out)
def p9(rr,p):
    return nmod_poly([18*rr**3-33*rr*rr+15*rr,-18*rr**3+29*rr*rr-14*rr+5,6*rr*rr-4*rr-4],p)
def BW(rr,ss,p):
    Q0=(6*rr*rr-15*rr+10)%p
    LB=rr*(6*rr*rr-4*rr*ss-11*rr+5*ss+5)%p
    JB=Q0*ss**3*(6*rr*ss*ss-15*rr*ss+10*rr-4*ss**3+9*ss*ss-5*ss)%p
    need(Q0 and LB,'unit actual B read')
    return JB*pow(LB,-1,p)%p
def scales(rr,ss,W,p,degree=5):
    X=nmod_poly([0,1],p);D=nmod_poly(d5,p)
    MR=rr**3*(6*rr*rr-15*rr+10)%p
    A=D(rr*X)-MR*D;B=D(ss*X)-W*D
    need(A.degree()==degree,'unit actual scale leader')
    return [(t,int(D(t))) for t in roots(A.gcd(B))]
def rational_W(rr,ss):
    X=sym.Symbol('X')
    H=X*(X-1)*(X-rr);D=(4-2*rr)*X**2-3*X+rr
    M=X**3*(6*X*X-15*X+10);Mr=M.subs(X,rr)
    Ps=[H*D,H*(X-sym.Rational(1,2))*(X-ss),-M+30*(ss-rr)/(rr-1)*H*(X-sym.Rational(1,2))]
    Js=[sym.integrate(sym.expand(a),X) for a in Ps]
    Ls=[a.subs(X,1)+(X-1)*(a.subs(X,rr)/Mr-a.subs(X,1))/(rr-1) for a in Js]
    W=next(sym.cancel(J.subs(X,ss)/L.subs(X,ss)) for J,L in zip(Js,Ls) if L.subs(X,ss))
    need(all(sym.cancel(J.subs(X,ss)-W*L.subs(X,ss))==0 for J,L in zip(Js,Ls)),'actual rational three reads')
    return W

rq,sq=sym.symbols('r s')
P=(6*rq*rq-4*rq-4)*sq*sq+(-18*rq**3+29*rq*rq-14*rq+5)*sq+18*rq**3-33*rq*rq+15*rq
need(sym.expand(P.subs(rq,2)-3*(4*sq*sq-17*sq+14))==0,'linear ninth')
p=131
sslist=roots(p9(2,p),2)
need(sslist==[53,115],'linear entire split')
for ss in sslist:
    need(scales(2,ss,BW(2,ss,p),p,4)==[],'linear scale gcd one')
print('linear r=2: both residue s roots, scale gcd one at 131')
need(sym.expand(P.subs(rq,sym.Rational(3,2))-(sq-2)*(7*sq-9)/2)==0,'r=3/2 roots')
need(sym.expand(P.subs(rq,sym.Rational(5,6))+sq*(57*sq-55)/18)==0,'r=5/6 roots')
pairs=[(sym.Rational(3,2),sym.Integer(2),sym.Integer(2)),(sym.Rational(3,2),sym.Rational(9,7),sym.Rational(29889,16807)),(sym.Rational(5,6),sym.Rational(55,57),sym.Rational(199120625,200564019))]
p=101
for rn,sn,wn in pairs:
    need(rational_W(rn,sn)==wn,'actual rational W')
    rr,ss,W=(modq(v,p) for v in [rn,sn,wn])
    need(scales(rr,ss,W,p)==[],'rational scale gcd one')
print('all three rational exceptional pairs: scale gcd one at 101')

# A simple chosen good place of the entire irreducible factor.
p=101;rr=14
pol=nmod_poly(a68,p)
need(pol.degree()==68 and pol(rr)==0 and pol.derivative()(rr),'simple degree-preserved r place')
need(rr not in [0,1,2,pow(2,-1,p)],'actual r guards')
sslist=roots(p9(rr,p),2)
need(sslist==[20,94],'complete ninth split')
out=[]
for ss in sslist:
    need(ss not in [0,1,rr] and ((4-2*rr)*ss*ss-3*ss+rr)%p,'unit s guards')
    W=BW(rr,ss,p)
    for tau,q0 in scales(rr,ss,W,p):
        need(tau and q0,'unit scale and actual marker')
        out.append((ss,tau,W,q0))
need(out==[(20,39,70,95)],'entire origin good-place fibre')
print('degree68 good place p101 r14: s,scale,W,slope',out)

# Exact normalized first-eight congruence, independent of the
# earlier two dirty labels' unknown product.
X,rs,ks=sym.symbols('X r k')
D=(4-2*rs)*X**2-3*X+rs
H4=(X-1)*(X-rs)*(X**2+(-sym.Rational(1,2)-(rs+1)*ks/rs)*X+ks)
K4=X*(X-1)*(X-rs)*(X-sym.Rational(1,2))
rho=rs/(2*ks*rs-4*ks+rs)
need(sym.cancel(sym.rem(rho*H4-K4,D,X))==0,'earlier dirty product eliminated')
print('exact congruence rho H4 = K4 modulo D')

# The new dense head-fit obstruction at that entire residue fibre.
ss,tau,W,q0=out[0]
P=lambda a:nmod_poly(a,p)
X=P([0,1])
D=(4-2*rr)*X*X-3*X+rr
M=X**3*(6*X*X-15*X+10)
K4=X*(X-1)*(X-rr)*(X-pow(2,-1,p))
D5=P(d5)
need(D5(tau)==q0 and D.degree()==2 and D(ss) and D(0) and D(1) and D(rr) and D(pow(2,-1,p)),'unit residue denominators')
one,I,_=K4.xgcd(D)
need(one.degree()==0 and one[0],'unit inverse K4')
T=(D5(tau*X)-q0*M)*I*pow(int(one[0]),-1,p)%D
need((K4*T-(D5(tau*X)-q0*M))%D==0,'actual unique normalized affine remainder')
rhs=(-30*q0*(ss-rr)*pow(rr-1,-1,p))%p
res=(int(T(ss))-rhs)%p
need(T==P([28,98]) and int(T(ss))==69 and rhs==52 and res==17,'dense head-fit residual')
print('dense affine remainder 98 X + 28: read 69, required 52, residual 17 mod101')
print('entire dense origin marker impossible')
