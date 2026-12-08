import hashlib
from math import gcd,lcm
from itertools import combinations
from flint import fmpq_mpoly_ctx,fmpq,nmod_poly
import sympy as sym

def need(v,label):
    if not bool(v): raise RuntimeError(label)

# The earlier dirty product disappears modulo the fitted quadratic.
XX,rr,kk=sym.symbols('X r k')
DD=(4-2*rr)*XX**2-3*XX+rr
HH=XX*(XX-1)*(XX-rr)
HH4=(XX-1)*(XX-rr)*(XX**2+(-sym.Rational(1,2)-(rr+1)*kk/rr)*XX+kk)
rho=rr/(2*kk*rr-4*kk+rr)
need(sym.cancel(sym.rem(sym.expand(rho*HH4-HH*(XX-sym.Rational(1,2))),DD,XX))==0,'normalized H4 congruence')
need(sym.factor(sym.discriminant(DD,XX))==8*rr**2-16*rr+9 or sym.expand(sym.discriminant(DD,XX)-(8*rr**2-16*rr+9))==0,'fitted positive discriminant')
print('original H4/rho congruence: exact')

# Exact integer/rational scale elimination; no finite-field root search
# is used to infer the characteristic-zero projection.
ctx=fmpq_mpoly_ctx.get(('r','s','e','t'),'lex')
r,s,e,t=ctx.gens()
f=[0,-1,20,-120,300,-330,132]
D5=132*e**5-330*e**4+300*e**3-120*e*e+20*e-1
Q4=66*e**4-132*e**3+84*e*e-18*e+1
need(D5==(2*e-1)*Q4,'fixed host split')
g=[sum(f[k]*e**(k-j-1) for k in range(j+1,7)) for j in range(1,6)]
M=r**3*(6*r*r-15*r+10)
L=r*(6*r*r-4*r*s-11*r+5*s+5)
J=(6*r*r-15*r+10)*s**3*(6*r*s*s-15*r*s+10*r-4*s**3+9*s*s-5*s)
N1=sum(g[j-1]*(r**j-M)*t**(j-1) for j in range(1,6))/(r*(r-1))
N2=sum(g[j-1]*(s**j*L-J)*t**(j-1) for j in range(1,6))
P9=(6*r*r-4*r-4)*s*s+(-18*r**3+29*r*r-14*r+5)*s+18*r**3-33*r*r+15*r
R=N1.resultant(N2,'t')
need(tuple(R.degrees())==(24,24,16,0),'first exact resultant degrees')
R=divmod(R,D5)[1]
divisor=s**4*(s-1)**4*(s-r)**4
R,rem=divmod(R,divisor);need(rem==0,'exact inner guarded division')
need(tuple(R.degrees())==(20,12,4,0),'inner divided degrees')
T=R.resultant(P9,'s')
need(tuple(T.degrees())==(72,0,8,0),'outer exact resultant degrees')
T=divmod(T,D5)[1]
divisor=r**12*(r-1)**4*(2*r-3)**4*(6*r-5)**4
T,rem=divmod(T,divisor);need(rem==0,'exact outer division')
need(tuple(T.degrees())==(48,0,4,0),'outer reduced degrees')
print('exact resultants: (24,24,16), (20,12,4), (72,0,8), (48,0,4)')

def intpoly(g0):
    d=g0.to_dict()
    need(all(j==k==l==0 for i,j,k,l in d),'univariate projection')
    coeff=[d.get((i,0,0,0),fmpq(0)) for i in range(g0.degrees()[0]+1)]
    den=lcm(*[int(v.denominator) for v in coeff])
    ints=[int(v.numerator)*(den//int(v.denominator)) for v in coeff]
    cont=gcd(*ints);ints=[i//cont for i in ints]
    if ints[-1]<0:ints=[-i for i in ints]
    return ints

def factors(g0):
    c,fac=g0.factor()
    rec=ctx.constant(c)
    for h,m in fac:rec*=h**m
    need(rec==g0,'exact rational factor reconstruction')
    return [(intpoly(h),m) for h,m in fac]

def hashpoly(a):
    return hashlib.sha256(','.join(map(str,a)).encode()).hexdigest()
hm=factors(T.subs({'e':fmpq(1,2)}))
hq=factors(T.resultant(Q4,'e'))
need(sorted((len(a)-1,m) for a,m in hm)==[(2,4),(40,1)],'midpoint factors')
need(sorted((len(a)-1,m) for a,m in hq)==[(2,16),(160,1)],'quartic norm factors')
need(next(a for a,m in hm if len(a)==3)==next(a for a,m in hq if len(a)==3)==[15,-23,9],'positive quadratic')
a40=next(a for a,m in hm if len(a)==41)
a160=next(a for a,m in hq if len(a)==161)
need(hashpoly(a40)=='f84644539c06627144c48100fe85888f642b04d562adda880f182def0bd240cc','degree40 primitive coefficients')
need(hashpoly(a160)=='9e8def3e89b5c6fbd1587d958d14853ae3d5ee0059954daacb6e095c7bf1df1f','degree160 primitive coefficients')
print('projection factors: midpoint degree40, four-host norm degree160, positive 9r^2-23r+15')

# Independently certify the two large factors irreducible over Q.
def rabin(g0,p):
    d=g0.degree(); x=nmod_poly([0,1],p)%g0
    bad={d//q for q in sym.factorint(d)}
    y=x
    for j in range(1,d+1):
        y=y.pow_mod(p,g0)
        if j in bad:need((y-x).gcd(g0).degree()==0,'Rabin proper factor veto')
    need(y==x,'Rabin Frobenius')
def irreducible_by_degrees(a,records):
    n=len(a)-1;possible=set(range(n+1))
    for p,ds in records:
        need(a[-1]%p,'unit polynomial leading coefficient')
        q=nmod_poly(a,p);c,fac=q.factor()
        prod=nmod_poly([c],p)
        for h,m in fac:
            need(m==1,'squarefree residue factorization')
            rabin(h,p);prod*=h
        need(prod==q and sorted(h.degree() for h,m in fac)==ds,'residue factors')
        poss={0}
        for d in ds:poss|={v+d for v in list(poss)}
        possible&=poss
    need(possible=={0,n},'irreducibility degree intersection')
irreducible_by_degrees(a40,[(13,[1,1,2,3,33]),(19,[2,9,9,10,10]),(37,[15,25])])
irreducible_by_degrees(a160,[(19,[4,16,24,116]),(29,[4,4,6,10,34,38,64]),(37,[4,4,8,24,44,76]),(41,[2,2,4,6,8,28,28,40,42]),(47,[2,4,4,20,20,20,34,56]),(73,[18,30,50,62])])
print('degree40 and degree160 irreducible: exact residue Frobenius and degree intersections')

def modq(v,p):
    return int(v.numerator)%p*pow(int(v.denominator)%p,-1,p)%p
Td=T.to_dict()
def Te(rr,p):
    arr=[0]*5
    for (i,j,k,l),v in Td.items():
        arr[k]=(arr[k]+modq(v,p)*pow(rr,i,p))%p
    return nmod_poly(arr,p)
def roots(poly,degree=None):
    if degree is not None:need(poly.degree()==degree,'full residue leader')
    need(not poly.is_zero(),'nonzero residue polynomial')
    p=poly.modulus(); c,fac=poly.factor();out=[]
    prod=nmod_poly([c],p)
    for h,m in fac:
        need(h.degree()==1 and m==1,'entire simple split fibre')
        prod*=h
        out.append((-int(h[0])*pow(int(h[1]),-1,p))%p)
    need(prod==poly and len(out)==poly.degree(),'full split roots')
    return sorted(out)
def p9(rr,p):
    return nmod_poly([18*rr**3-33*rr*rr+15*rr,-18*rr**3+29*rr*rr-14*rr+5,6*rr*rr-4*rr-4],p)
def scale(rr,ss,ee,W,p):
    gg=[sum(f[k]*pow(ee,k-j-1,p) for k in range(j+1,7))%p for j in range(1,6)]
    MR=rr**3*(6*rr*rr-15*rr+10)%p
    N1=nmod_poly([gg[j-1]*(pow(rr,j,p)-MR) for j in range(1,6)],p)
    N2=nmod_poly([gg[j-1]*(pow(ss,j,p)-W) for j in range(1,6)],p)
    need(N1.degree()==4,'unit scale leader')
    return roots(N1.gcd(N2))
def B_W(rr,ss,p):
    Q0=(6*rr*rr-15*rr+10)%p
    LB=rr*(6*rr*rr-4*rr*ss-11*rr+5*ss+5)%p
    JB=Q0*ss**3*(6*rr*ss*ss-15*rr*ss+10*rr-4*ss**3+9*ss*ss-5*ss)%p
    need(Q0 and LB,'unit actual B evaluation')
    return JB*pow(LB,-1,p)%p

# Three rational exceptional clock pairs; the B-pivot can vanish.
def rational_W(r0,s0):
    H=XX*(XX-1)*(XX-r0);D=(4-2*r0)*XX**2-3*XX+r0
    M=XX**3*(6*XX*XX-15*XX+10);R=M.subs(XX,r0)
    Ps=[H*D,H*(XX-sym.Rational(1,2))*(XX-s0),-M+30*(s0-r0)/(r0-1)*H*(XX-sym.Rational(1,2))]
    Js=[sym.integrate(sym.expand(a),XX) for a in Ps]
    Ls=[a.subs(XX,1)+(XX-1)*(a.subs(XX,r0)/R-a.subs(XX,1))/(r0-1) for a in Js]
    W=next(sym.cancel(J.subs(XX,s0)/L.subs(XX,s0)) for J,L in zip(Js,Ls) if L.subs(XX,s0))
    need(all(sym.cancel(J.subs(XX,s0)-W*L.subs(XX,s0))==0 for J,L in zip(Js,Ls)),'rational three reads')
    return W
rq,sq=sym.symbols('r s')
P=(6*rq*rq-4*rq-4)*sq*sq+(-18*rq**3+29*rq*rq-14*rq+5)*sq+18*rq**3-33*rq*rq+15*rq
need(sym.expand(P.subs(rq,sym.Rational(3,2))-(sq-2)*(7*sq-9)/2)==0,'r=3/2 all roots')
need(sym.expand(P.subs(rq,sym.Rational(5,6))+sq*(57*sq-55)/18)==0,'r=5/6 all roots')
p=113
es=roots(nmod_poly([-1,20,-120,300,-330,132],p),5)
need(es==[7,21,57,93,107],'fixed complete split')
for rn,sn,wn in [(sym.Rational(3,2),sym.Integer(2),sym.Integer(2)),(sym.Rational(3,2),sym.Rational(9,7),sym.Rational(29889,16807)),(sym.Rational(5,6),sym.Rational(55,57),sym.Rational(199120625,200564019))]:
    need(rational_W(rn,sn)==wn,'rational true W')
    rr,ss,W=(modq(v,p) for v in [rn,sn,wn])
    for ee in es:need(scale(rr,ss,ee,W,p)==[],'rational scale gcd one')
    print('rational',rn,sn,'all five host scale gcds one mod113')

# Actual stage-ten determinant AND sixth-dirty marker divided difference.
def stage10(rr,ss,ee,tau,W,p):
    inv=lambda a:pow(int(a)%p,-1,p)
    P=lambda a:nmod_poly(a,p)
    X=P([0,1]);M=X**3*(6*X*X-15*X+10)
    H=X*(X-1)*(X-rr);D=(4-2*rr)*X*X-3*X+rr
    need(D.degree()==2 and D(ss) and D(0) and D(1) and D(rr) and D(inv(2)),'unit actual fitted guards')
    K4=H*(X-inv(2))
    one,I,_=K4.xgcd(D)
    need(one.degree()==0 and one[0],'invertible K4')
    I=I*inv(one[0])%D
    R=M(rr)
    need(R and rr%p!=1,'unit affine guards')
    Pps=[H*D,H*(X-inv(2))*(X-ss),-M+30*(ss-rr)*inv(rr-1)*H*(X-inv(2))]
    Js=[g0.integral() for g0 in Pps]
    Ls=[P([J(1),0])+(X-1)*((J(rr)*inv(R)-J(1))*inv(rr-1)) for J in Js]
    need(all(J(ss)==W*L(ss) for J,L in zip(Js,Ls)),'true ninth three reads')
    kap=-30*(ss-rr)*inv(rr-1)
    Us=[]
    for J,L in zip(Js,Ls):
        u0=I*(J-M*L)%D
        U=u0+(kap*L(ss)-u0(ss))*inv(D(ss))*D
        need(U.degree()<=2 and U(ss)==kap*L(ss) and (K4*U-(J-M*L))%D==0,'normalized genuine U')
        Us.append(U)
    AB,ra=divmod(Us[0]*Ls[1]-Us[1]*Ls[0],X-ss)
    BC,rb=divmod(Us[1]*Ls[2]-Us[2]*Ls[1],X-ss)
    need(ra==rb==0,'exact known s factor')
    va=Pps[0](ss);vc=Pps[2](ss)+W
    need(va,'actual ninth pivot')
    GG=va*BC+vc*AB
    xs=roots(GG,2)
    need(all(x0 not in [1,rr,ss] and D(x0) for x0 in xs),'all potential x preserve denominators')
    gcoeff=[sum(f[k]*pow(ee,k-j-1,p) for k in range(j+1,7))%p for j in range(1,6)]
    G=P([0]+gcoeff);F=P(f)
    qt=G(tau)*(tau*X-ee)
    need(G(tau),'true scale marker at first clean')
    N=F(tau*X)-M*qt
    out=[]
    for x0 in xs:
        K6=K4*(X-ss)*(X-x0)
        one,I2,_=K6.xgcd(D)
        need(one.degree()==0 and one[0],'unit full marker denominator')
        U=I2*inv(one[0])*N%D
        lb=Ls[1](x0)
        value=int(-int(U[1])*inv(4-2*rr)*lb*(x0-ss)*D(x0)-30*(ss-rr)*inv(rr-1)*qt(ss)*lb*D(x0)*inv(D(ss))-Us[1](x0)*qt(x0))
        need(value,'six-site marker interpolation obstruction')
        out.append((x0,value))
    return tuple(out)

for a,n,p,rr,ee,ssExpected,tauExpected,WExpected,xExpected in [
    (a40,40,103,10,52,76,93,40,((6,100),(54,25))),
    (a160,160,109,105,39,18,86,46,((74,88),(102,54)))]:
    pol=nmod_poly(a,p)
    need(pol.degree()==n and pol(rr)==0 and pol.derivative()(rr),'simple chosen number-field place')
    need(rr not in [0,1,2,pow(2,-1,p)],'nonzero original r guards')
    if n==40:eh=[pow(2,-1,p)]
    else:
        eh=roots(Te(rr,p).gcd(nmod_poly([1,-18,84,-132,66],p)),1)
    need(eh==[ee],'all allowed host residue lifts')
    sslist=roots(p9(rr,p),2)
    want=[72,76] if n==40 else [18,24]
    need(sslist==want,'all allowed ninth residues')
    complete=[]
    for e0 in eh:
        for s0 in sslist:
            need(s0 not in [0,1,rr] and ((4-2*rr)*s0*s0-3*s0+rr)%p,'unit ninth guards')
            W0=B_W(rr,s0,p)
            for tau0 in scale(rr,s0,e0,W0,p):
                need(tau0,'actual nonzero scale residue')
                complete.append((e0,s0,tau0,W0,stage10(rr,s0,e0,tau0,W0,p)))
    need(complete==[(ee,ssExpected,tauExpected,WExpected,xExpected)],'complete actual number-field fibre')
    print('degree',n,'mod',p,'r',rr,'complete fibre',complete)
print('entire shared quadratic six-dirty chart excluded')
