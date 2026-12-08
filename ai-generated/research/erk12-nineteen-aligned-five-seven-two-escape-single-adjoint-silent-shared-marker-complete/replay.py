import hashlib
from math import gcd,lcm
from flint import fmpq_mpoly_ctx,fmpq,nmod_poly
import sympy as sym

def need(v,label):
    if not bool(v):raise RuntimeError(label)
XX,rr_sym,kk=sym.symbols('X r k')
f=[0,-1,20,-120,300,-330,132]
def ipoly(q):
    ds=q.to_dict()
    n=len(q.degrees())
    need(all(all(x==0 for x in mon[1:]) for mon in ds),'univariate projection')
    a=[ds.get((i,)+(0,)*(n-1),fmpq(0)) for i in range(q.degrees()[0]+1)]
    den=lcm(*[int(v.denominator) for v in a])
    vv=[int(v.numerator)*(den//int(v.denominator)) for v in a]
    cont=gcd(*vv);vv=[v//cont for v in vv]
    if vv[-1]<0:vv=[-v for v in vv]
    return vv
def factor_checked(q,ctx):
    c,fac=q.factor();prod=ctx.constant(c)
    for v,m in fac:prod*=v**m
    need(prod==q,'exact factor reconstruction')
    return [(ipoly(v),m) for v,m in fac]
def digest(v):return hashlib.sha256(','.join(map(str,v)).encode()).hexdigest()
def divide(q,d,label):
    v,rem=divmod(q,d);need(rem==0,label);return v

# Occupied interior host at physical clean 5, 7, or 9.
ctx=fmpq_mpoly_ctx.get(('r','s','e'),'lex')
r,s,e=ctx.gens()
D5=132*e**5-330*e**4+300*e**3-120*e*e+20*e-1
Q4=66*e**4-132*e**3+84*e*e-18*e+1
need(D5==(2*e-1)*Q4,'fixed split')
g=[sum(f[k]*e**(k-j-1) for k in range(j+1,7)) for j in range(1,6)]
M=r**3*(6*r*r-15*r+10)
L=r*(6*r*r-4*r*s-11*r+5*s+5)
J=(6*r*r-15*r+10)*s**3*(6*r*s*s-15*r*s+10*r-4*s**3+9*s*s-5*s)
P9=(6*r*r-4*r-4)*s*s+(-18*r**3+29*r*r-14*r+5)*s+18*r**3-33*r*r+15*r
def G(arg):return sum(g[j-1]*arg**j for j in range(1,6))
Eps=[L*M*G(s*e)-J*G(r*e),
     sum(g[j-1]*e**j*r**(5-j)*(L*s**j-J) for j in range(1,6)),
     sum(g[j-1]*e**j*s**(5-j)*(r**j-M) for j in range(1,6))]
innerdiv=[r*s*(s-r)*(6*r*r-15*r+10),s*(s-1),r*(r-1)]
outerdiv=[r**3*(r-1)*(2*r-3)*(6*r-5)*(9*r*r-23*r+15),
          r**4*(r-1)*(2*r-3)*(6*r-5)*(9*r*r-23*r+15),r**2]
expect_deg=[(19,0,4),(25,0,4),(18,0,4)]
expect_hash=[
 ('b3f40d8789c9b5061888f015c5f7a47a8933d444e463f2eb8b043e35be51d0dc','19d480496062a4fc7ab1e6288f99e51a03dcfeb3ef352dab0d7c721b1d3b44b0'),
 ('fc58c76ba26460a803fbdd592a95f52b3ce3472287c94f97acb2977354485946','2fe43a4a0b34f13ffe1f2551e68f602b878665cafb3329ac759a50f5539f71a4'),
 ('e5e8c27d7d0eb62e19bc82ca2a25c942104baf1c5d59f9c48a10ed8712933e41','38694694c6d39047db3b3a9fab7b4e01f536a9a47f500b20b914912c3d8eb9a6')]
exp=[(11,44),(15,64),(16,64)]
pack=[]
for i,Ep in enumerate(Eps):
    Ep=divide(divmod(Ep,D5)[1],innerdiv[i],'actual inner division')
    res=divmod(Ep.resultant(P9,'s'),D5)[1]
    need(tuple(res.degrees())==expect_deg[i],'actual occupied projection degree')
    res=divide(res,outerdiv[i],'actual outer division')
    fm=factor_checked(res.subs({'e':fmpq(1,2)}),ctx)
    fq=factor_checked(res.resultant(Q4,'e'),ctx)
    need(sorted((len(v)-1,m) for v,m in fm)==([(1,1),(15,1)] if i==1 else [(exp[i][0],1)]),'midpoint projection factor pattern')
    need([(len(v)-1,m) for v,m in fq]==[(exp[i][1],1)],'host quartic projection factor pattern')
    if i==1:need(next(v for v,m in fm if len(v)==2)==[-3,2],'extra rational midpoint factor')
    a=next(v for v,m in fm if len(v)>2);b=fq[0][0]
    need((digest(a),digest(b))==expect_hash[i],'primitive occupied projection hashes')
    pack.append((res,a,b))
    print('occupied host',i+5 if i==0 else (7 if i==1 else 9),'exact factors',exp[i])

# Origin shared: G_0=D5, not divisible by the scale.
ctx0=fmpq_mpoly_ctx.get(('r','s','t'),'lex')
r0,s0,t0=ctx0.gens()
d5=f[1:]
M0=r0**3*(6*r0*r0-15*r0+10)
L0=r0*(6*r0*r0-4*r0*s0-11*r0+5*s0+5)
J0=(6*r0*r0-15*r0+10)*s0**3*(6*r0*s0*s0-15*r0*s0+10*r0-4*s0**3+9*s0*s0-5*s0)
P90=(6*r0*r0-4*r0-4)*s0*s0+(-18*r0**3+29*r0*r0-14*r0+5)*s0+18*r0**3-33*r0*r0+15*r0
N1=sum(d5[j]*(r0**j-M0)*t0**j for j in range(6))/(r0-1)
N2=sum(d5[j]*(s0**j*L0-J0)*t0**j for j in range(6))
A=N1.resultant(N2,'t');need(tuple(A.degrees())==(35,30,0),'origin inner degree')
A=divide(A,(s0-1)**5*(s0-r0)**5,'origin inner division')
B=A.resultant(P90,'s');need(tuple(B.degrees())==(115,0,0),'origin projection degree')
B=divide(B,r0**20*(r0-1)**7*(2*r0-3)**5*(6*r0-5)**5*(9*r0*r0-23*r0+15)**5,'origin outer division')
fo=factor_checked(B,ctx0)
need([(len(v)-1,m) for v,m in fo]==[(68,1)],'origin projection factor')
a68=fo[0][0]
need(digest(a68)=='629a04818f020f090181fb26478226d69903e7e883b375d224e3b5bd7fd82654','origin primitive coefficients')
print('origin exact projection factor degree68')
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

sieves=[
 ([(7,[1,1,1,8]),(13,[1,10]),(19,[2,9])],[(19,[16,28]),(37,[20,24])]),
 ([(17,[2,2,2,9]),(19,[1,2,12]),(37,[3,12])],[(19,[4,12,12,16,20]),(31,[6,8,16,16,18]),(37,[4,8,24,28]),(79,[8,56])]),
 ([(13,[1,1,14]),(17,[1,7,8]),(23,[2,2,3,4,5])],[(19,[64])])]
for i,(res,a,b) in enumerate(pack):
    irreducible_by_degrees(a,sieves[i][0]);irreducible_by_degrees(b,sieves[i][1])
irreducible_by_degrees(a68,[(13,[1,2,4,5,9,47]),(19,[2,66]),(41,[8,17,43])])
print('all seven large factors irreducible: exact residue products, Rabin and degree intersections')
def modq(v,p):
    return int(v.numerator)%p*pow(int(v.denominator)%p,-1,p)%p

def evale(res,rr,p):
    arr=[0]*5
    for (i,j,k),v in res.to_dict().items():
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
def B_W(rr,ss,p):
    Q0=(6*rr*rr-15*rr+10)%p
    LB=rr*(6*rr*rr-4*rr*ss-11*rr+5*ss+5)%p
    JB=Q0*ss**3*(6*rr*ss*ss-15*rr*ss+10*rr-4*ss**3+9*ss*ss-5*ss)%p
    need(Q0 and LB,'unit actual B evaluation')
    return JB*pow(LB,-1,p)%p

def rational_W(r0,s0):
    H=XX*(XX-1)*(XX-r0);D=(4-2*r0)*XX**2-3*XX+r0
    M=XX**3*(6*XX*XX-15*XX+10);R=M.subs(XX,r0)
    Ps=[H*D,H*(XX-sym.Rational(1,2))*(XX-s0),-M+30*(s0-r0)/(r0-1)*H*(XX-sym.Rational(1,2))]
    Js=[sym.integrate(sym.expand(a),XX) for a in Ps]
    Ls=[a.subs(XX,1)+(XX-1)*(a.subs(XX,r0)/R-a.subs(XX,1))/(r0-1) for a in Js]
    W=next(sym.cancel(J.subs(XX,s0)/L.subs(XX,s0)) for J,L in zip(Js,Ls) if L.subs(XX,s0))
    need(all(sym.cancel(J.subs(XX,s0)-W*L.subs(XX,s0))==0 for J,L in zip(Js,Ls)),'rational three reads')
    return W

def marker(i,rr,ss,ee,W,p):
    inv=lambda a:pow(int(a)%p,-1,p)
    G=nmod_poly([0]+[sum(f[k]*pow(ee,k-j-1,p) for k in range(j+1,7))%p for j in range(1,6)],p)
    M=rr**3*(6*rr*rr-15*rr+10)%p
    need(M and rr and ss,'unit occupied scale denominator')
    tau=[ee,ee*inv(rr)%p,ee*inv(ss)%p][i]
    slope=int(G(rr*tau))*inv(M)%p if i==0 else int(G(tau))
    ok=[M*G(ss*tau)-W*G(rr*tau),G(ss*tau)-W*G(tau),G(rr*tau)-M*G(tau)][i]==0
    return (ok,tau,slope)

def origin_scales(rr,ss,W,p,degree=5):
    X=nmod_poly([0,1],p);D=nmod_poly(f[1:],p)
    MR=rr**3*(6*rr*rr-15*rr+10)%p
    N1=D(rr*X)-MR*D;N2=D(ss*X)-W*D
    need(N1.degree()==degree,'origin scale unit leader')
    return [(tau,int(D(tau))) for tau in roots(N1.gcd(N2))]
def stage10(rr,ss,ee,tau,W,slope,p):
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
    qt=slope*(tau*X-ee)
    need(slope,'unit actual marker slope')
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


# Whole characteristic-zero linear branch, including occupied host.
rq,sq=sym.symbols('r s')
P=(6*rq*rq-4*rq-4)*sq*sq+(-18*rq**3+29*rq*rq-14*rq+5)*sq+18*rq**3-33*rq*rq+15*rq
need(sym.expand(P.subs(rq,2)-3*(4*sq*sq-17*sq+14))==0,'linear ninth equation')
p=181;es=roots(nmod_poly(f[1:],p),5);sslist=roots(p9(2,p),2)
need(es==[52,81,91,101,130] and sslist==[60,80],'complete linear split')
count=0
for i in range(3):
    for ee in es:
        for ss in sslist:
            W=B_W(2,ss,p)
            need(not marker(i,2,ss,ee,W,p)[0],'linear occupied host scale')
            count+=1
need(count==30,'all linear occupied cases')
p=131;sslist=roots(p9(2,p),2)
need(sslist==[53,115],'linear origin split')
for ss in sslist:need(origin_scales(2,ss,B_W(2,ss,p),p,4)==[],'linear origin scale gcd')
print('linear fit: all30 occupied interior pairs and both origin pairs excluded')

# Rational exceptional projected r, with true W even for singular B read.
need(sym.expand(P.subs(rq,sym.Rational(3,2))-(sq-2)*(7*sq-9)/2)==0,'r=3/2 roots')
need(sym.expand(P.subs(rq,sym.Rational(5,6))+sq*(57*sq-55)/18)==0,'r=5/6 roots')
pairs=[(sym.Rational(3,2),sym.Integer(2),sym.Integer(2)),(sym.Rational(3,2),sym.Rational(9,7),sym.Rational(29889,16807)),(sym.Rational(5,6),sym.Rational(55,57),sym.Rational(199120625,200564019))]
for rn,sn,wn in pairs:need(rational_W(rn,sn)==wn,'actual rational three reads')
p=113;es=roots(nmod_poly(f[1:],p),5)
need(es==[7,21,57,93,107],'complete rational host roots')
for i in range(3):
    for j,(rn,sn,wn) in enumerate(pairs):
        rr,ss,W=(modq(v,p) for v in [rn,sn,wn])
        out=[]
        for ee in es:
            valid,tau,slope=marker(i,rr,ss,ee,W,p)
            if not valid:continue
            if (i,j)==(1,0):
                need(ee==57,'rational special only midpoint')
                out.append((ee,tau,slope))
            else:
                out.append((ee,tau,slope,stage10(rr,ss,ee,tau,W,slope,p)))
        want=[(57,modq(sym.Rational(1,3),p),modq(sym.Rational(14,81),p))] if (i,j)==(1,0) else [(21,14,102,((76,71),(107,46)))] if (i,j)==(1,1) else []
        need(out==want,'all rational occupied host residue cases')
# The one exact midpoint with q at the marker, not a modular guard rejection.
x=XX;r_=sym.Rational(3,2);s_=sym.Integer(2);eta=sym.Rational(1,2);tau=sym.Rational(1,3);W=sym.Integer(2)
D=(4-2*r_)*x*x-3*x+r_;H=x*(x-1)*(x-r_);K4=H*(x-sym.Rational(1,2));M=x**3*(6*x*x-15*x+10)
Ps=[H*D,H*(x-sym.Rational(1,2))*(x-s_),-M+30*(s_-r_)/(r_-1)*H*(x-sym.Rational(1,2))]
Js=[sym.integrate(sym.expand(q),x) for q in Ps]
Ls=[sym.factor(J.subs(x,1)+(x-1)*(J.subs(x,r_)/M.subs(x,r_)-J.subs(x,1))/(r_-1)) for J in Js]
Us=[]
for J,L in zip(Js,Ls):
    U0=sym.rem(sym.invert(K4,D,x)*(J-M*L),D,x)
    Us.append(sym.factor(U0+(-30*(s_-r_)*L.subs(x,s_)/(r_-1)-U0.subs(x,s_))/D.subs(x,s_)*D))
va=Ps[0].subs(x,s_);vc=Ps[2].subs(x,s_)+W
GG=sym.cancel((va*(Us[1]*Ls[2]-Us[2]*Ls[1])+vc*(Us[0]*Ls[1]-Us[1]*Ls[0]))/(x-s_))
need(sym.expand(GG-(x-1)*(9*x-20)/16)==0,'rational midpoint exact G10')
xx=sym.Rational(20,9)
need(D.subs(x,xx)==-sym.Rational(37,162) and xx not in [1,r_,s_],'actual midpoint x guard')
F=sum(f[i]*x**i for i in range(7));G=sym.cancel(F/(x-eta));slope=G.subs(x,tau)
need(slope==sym.Rational(14,81),'rational midpoint marker slope')
qt=slope*(tau*x-eta);N=F.subs(x,tau*x)-M*qt
K6=K4*(x-s_)*(x-xx);Z=sym.rem(N*sym.invert(K6,D,x),D,x)
lb=Ls[1].subs(x,xx)
value=sym.cancel(-sym.Poly(Z,x).coeff_monomial(x)/(4-2*r_)*lb*(xx-s_)*D.subs(x,xx)-30*(s_-r_)/(r_-1)*qt.subs(x,s_)*lb*D.subs(x,xx)/D.subs(x,s_)-Us[1].subs(x,xx)*qt.subs(x,xx))
need(value==sym.Rational(17,118098),'rational midpoint exact marker veto')
p=101
for rn,sn,wn in pairs:
    rr,ss,W=(modq(v,p) for v in [rn,sn,wn])
    need(origin_scales(rr,ss,W,p)==[],'origin rational scale gcd')
print('all rational exceptions excluded; one midpoint exact marker residual 17/118098')

# Chosen good places of every large occupied-interior factor.
rows=[
 (0,0,101,64,[51],[2,89],[(51,89,51,72,47,((9,26),(74,95)))]),
 (0,1,131,58,[91],[14,36],[(91,14,91,41,12,((15,16),(95,61)))]),
 (1,0,101,54,[51],[89,94],[(51,94,29,12,34,((22,71),(74,14)))]),
 (1,1,113,8,[93],[31,83],[(93,83,54,75,48,((24,102),(43,78)))]),
 (2,0,101,39,[51],[17,43],[(51,43,74,22,51,((55,51),(78,48)))]),
 (2,1,113,32,[107],[63,108],[(107,108,69,26,26,((35,62),(44,29)))])]
for i,k,p,rr,eh,sh,want in rows:
    res,a,b=pack[i];arr=[a,b][k];n=len(arr)-1
    pol=nmod_poly(arr,p)
    need(pol.degree()==n and pol(rr)==0 and pol.derivative()(rr),'simple chosen number-field place')
    need(rr not in [0,1,2,pow(2,-1,p)],'unit r guards')
    es=[pow(2,-1,p)] if k==0 else roots(evale(res,rr,p).gcd(nmod_poly([1,-18,84,-132,66],p)),1)
    need(es==eh,'all host residues')
    sslist=roots(p9(rr,p),2)
    need(sslist==sh,'all ninth residues')
    out=[]
    for ee in es:
        for ss in sslist:
            need(ss not in [0,1,rr] and ((4-2*rr)*ss*ss-3*ss+rr)%p,'unit ninth guards')
            W=B_W(rr,ss,p)
            valid,tau,slope=marker(i,rr,ss,ee,W,p)
            if valid:
                need(tau and slope,'unit actual scale and marker')
                out.append((ee,ss,tau,W,slope,stage10(rr,ss,ee,tau,W,slope,p)))
    need(out==want,'complete occupied host fibre')
    print('occupied mode',i,'degree',n,'prime',p,'r',rr,'fibre',out)

# Origin degree68: all s and both x roots.
p=101;rr=14;pol=nmod_poly(a68,p)
need(pol.degree()==68 and pol(rr)==0 and pol.derivative()(rr),'origin simple chosen place')
sslist=roots(p9(rr,p),2);need(sslist==[20,94],'origin all ninth residues')
out=[]
for ss in sslist:
    need(ss not in [0,1,rr] and ((4-2*rr)*ss*ss-3*ss+rr)%p,'origin unit ninth guards')
    W=B_W(rr,ss,p)
    for tau,slope in origin_scales(rr,ss,W,p):
        need(tau and slope,'origin unit scale and slope')
        out.append((ss,tau,W,slope,stage10(rr,ss,0,tau,W,slope,p)))
need(out==[(20,39,70,95,((8,70),(99,88)))],'origin complete field fibre')
print('origin degree68 mod101 r14 complete fibre',out)
print('all occupied interior and origin shared-marker charts excluded')
