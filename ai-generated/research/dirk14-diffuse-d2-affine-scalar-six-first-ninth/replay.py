#!/usr/bin/env python3
import sympy as S
Y,X=S.symbols("Y X")
Q=S.Rational
Z=Q(0)
def poly(p,x=Y):return S.Poly(p,x).as_expr()
def prim(p,x=Y):
    P=S.Poly(p,x)
    return sum(c*x**(k[0]+1)/(k[0]+1) for k,c in P.terms())
def pfit(xs,ys,x=Y):
    return poly(S.interpolate(list(zip(xs,ys)),x),x)
def hull(xs,x=Y):return poly(S.prod(x-a for a in xs),x)
def val(p,t,x=Y):return p.subs(x,t)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def integ(p,x=X):return prim(p,x).subs(x,1)
def power_row(xs,m):return list(S.Matrix([[x**j for x in xs]for j in range(len(xs))]).inv()*S.Matrix(m))
def literal(ys,A,i,p):
    return dot(A[i],[p.subs(Y,t)for t in ys[:i+1]])



def Psum(a,b):
    m=max(len(a),len(b))
    return [(a[k]if k<len(a)else 0)+(b[k]if k<len(b)else 0)for k in range(m)]
def Pscale(a,c):
    return [v*c for v in a]
def Ptimes(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j]+=x*y
    return z
def Pvalue(p,x):
    v=0
    for q in reversed(p):
        v=v*x+q
    return v
def Pprim(p):
    return [0]+[v/(j+1)for j,v in enumerate(p)]
def Pcoeff(p,Y):
    p=S.Poly(p,Y)
    return list(reversed(p.all_coeffs()))
def Pdot(ps,cs):
    out=[0]
    for p,c in zip(ps,cs):
        out=Psum(out,Pscale(p,c))
    return out

def PGprod(p):
    out=[1]
    for z in p:out=Ptimes(out,z)
    return out
def bh(xs,one=None):
    if one is None:one=1+sum((z*0 for z in xs),0)
    return PGprod([-v,one]for v in xs)
def QL(xs):
    return [Pscale(r,1/Pvalue(r,x))for i,x in enumerate(xs)
        for r in [bh([z for j,z in enumerate(xs)if j!=i])]]

from flint import arb_poly
def Sprod(xs):
 w=1
 for x in xs:w*=x
 return w

def pshift(p,k):
    return [0]*k+p
def psub(p,q):
    return Psum(p,Pscale(q,-1))
def dee(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**i*p*dee([r[:i]+r[i+1:]for r in M[1:]])for i,p in enumerate(M[0]))
def linS(M,b):
    z=dee(M);n=len(M)
    return [dee([[b[k]if u==i else M[k][u]for u in range(n)]for k in range(n)])/z for i in range(n)]
def aframe(zz, y, datum, full=False, early=False, sixthsgn=1,scalarfirst=False,choose8=0):
    t,tau,gy,eta,a,b,x,c,d=zz
    ys,gs,ps,H,S0,A,JJ,mm=datum
    ys=list(ys);gs=list(gs);ps=list(ps);rows=list(A)
    z0=ys[0];u=ys[1]
    fit=lambda v,x:Pdot(QL(x),v)
    row=lambda v,x:[dot(r,v)for r in QL(x)]
    p0,p1=[fit([g*y**j for g,y in zip(gs,ys)],ys)for j in range(2)]
    pp0=Pvalue(psub(H,Pdot(ps,p0)),t)
    pp1=Pvalue(psub(S0,Pdot(ps,p1)),t)
    l0,l1=Pvalue(p0,t),Pvalue(p1,t)
    j0,j1=Pvalue(Pprim(p0),t),Pvalue(Pprim(p1),t)
    a0=pp1-t*pp0
    b0=l1*pp0-l0*pp1+t*j0-j1
    c0=l0*j1-l1*j0
    disc=b0*b0-4*a0*c0
    if early:return ((-b0+square(disc))/(2*a0),(-b0-square(disc))/(2*a0))
    k=(-b0+sixthsgn*square(disc))/(2*a0)
    d6=(k*pp0-j0)/(k-l0)
    rr=[t**(j+1)/(j+1)+k*Pvalue(p,t)-d6*t**j for j,p in enumerate(ps)]
    rows.append([*row(rr,ys),d6]);ys.append(t);gs.append(k)
    tp=fit([(dot(r,[x**5 for x in ys])-y**6/6)/g
             for r,y,g in zip(rows[1:],ys[1:],gs[1:])],ys[1:])
    ps.append(tp)
    marked=[[g*y**j for g,y in zip(gs,ys)]for j in range(3)]
    th=fit([dot(r,marked[2])/g for r,g in zip(rows[1:],gs[1:])],ys[1:])
    rj=[fit(f,ys)for f in marked]
    jr=[Pprim(r)for r in rj]
    rho=rj[1][-1]/rj[0][-1]
    ee=psub(rj[1],Pscale(rj[0],rho))[:5]
    le=psub(psub(S0,Pscale(H,rho)),Pdot(ps,ee))
    gt=Pvalue(Pprim(ee),tau)/Pvalue(le,tau)
    L5=bh(ys[1:])
    L6=pshift(L5,1)
    U2=psub(th,Pdot(ps,rj[2]))
    eeq=gt*Pvalue(U2,tau)-Pvalue(jr[2],tau)
    s=eeq/(gt*(th[4]-rj[2][5]*ps[5][4])*Pvalue(L5,tau)-tau*eeq)
    lam=lambda z:1+s*z
    Ns=[Ptimes([1,s],p)for p in ps]
    Ns[5]=psub(Ns[5],Pscale(L5,s*ps[5][4]))[:5]
    Nq=[Ptimes([1,s],p)for p in (H,S0,th)]
    Nq[2]=psub(Nq[2],Pscale(L5,s*th[4]))[:5]
    us=[psub(q,Pdot(Ns,r))for q,r in zip(Nq,rj)]
    Tar=lambda z,h:[z**(j+1)/(j+1)+h*Pvalue(p,z)for j,p in enumerate(Ns)]
    left=[gt*tau**j-Pvalue(p,tau)for j,p in enumerate(rj)]
    uig=[lam(y)*y**j for j in range(3)]
    vy=[Pvalue(p,y)for p in us]
    ry=[Pvalue(p,y)for p in rj]
    jy=[Pvalue(p,y)for p in jr]
    dd=lambda a,b:dee([[q,x,p]for q,x,p in zip(left,a,b)])
    a2=dd(uig,vy);b2=-dd(uig,jy)-dd(ry,vy);c2=dd(ry,jy)
    sd=b2*b2-4*a2*c2
    if choose8:
        hy=-2*c2/(b2+choose8*square(sd))
    else:hy=gy
    gy=lam(y)*hy
    mid=[hy*q-p for q,p in zip(uig,ry)]
    val=[hy*q-p for q,p in zip(vy,jy)]
    q2=dee([[a,b,c]for a,b,c in zip(left,mid,val)])
    A2,A1=left[1]-rho*left[0],mid[1]-rho*mid[0]
    B0,B1=val[1]-rho*val[0],val[2]-rho*val[1]
    p8,d8=(y*B0-B1)/((y-tau)*A2),(B1-tau*B0)/((y-tau)*A1)
    rows.append([*row(Tar(tau,gt/lam(tau)),ys),z0])
    rows.append([*row([v-p8*tau**j-d8*y**j for j,v in enumerate(Tar(y,hy))],ys),p8,d8])
    YS=[*ys,tau,y];gs0=[*gs,gt,gy]
    ts=YS[1:]
    hp=[*[g/lam(z)for g,z in zip(gs0[1:7],ts[:6])],hy]
    L=[z/(h*Sprod(z-u0 for k,u0 in enumerate(ts)if k!=i))for i,(z,h) in enumerate(zip(ts,hp))]
    xx=[eta*u for u in ts]
    dots=[dot(L,[Pvalue(u,x)for x in xx])for u in JJ]
    V0=Pdot(JJ[:6],[d0/m for d0,m in zip(dots,mm)])
    lc=V0[5]
    V=Pscale(V0,1/lc);K=-eta**5/lc
    rest=[a,b,x,c,d]
    A3=bh([1,a,b]);F=Ptimes(A3,A3)
    av=lambda a,b:(1-a)**4*((a-b)**2/30+(a-b)*(1-a)/30+(1-a)**2/105)
    chi=(av(a,b)*Pvalue(JJ[6],b)-av(b,a)*Pvalue(JJ[6],a))
    out=[q2/100,dots[6],*[Pvalue(V,u)for u in rest],10000*chi]
    XALL=[z0,1,*xx,*rest]
    O=bh(XALL)
    Ip=[sum(O[k]/(k-j)for k in range(j+1,15))for j in range(14)]
    I=lambda x:Pvalue(Ip,x)
    dO=[j*q for j,q in enumerate(O)if j]
    w=[I(x)/Pvalue(dO,x)for x in XALL]
    phys=[z0,*xx,x,c,d,a]
    act=[*YS,x/eta,c/eta,d/eta,a/eta]
    hh=[z0,*[K*u/I(u)for u in phys[1:]]]
    wN=[w[i]for i in [0,*range(2,9),11,12,13,9]]
    g9=hh[8]*lam(act[8])
    xt=act[8]
    da=[g9*xt**j-Pvalue(p,xt)for j,p in enumerate(rj)]
    eqs=[[a,b,c]for a,b,c in zip(left,mid,da)]
    RR=[hh[8]*Pvalue(p,xt)-Pvalue(j,xt)for p,j in zip(us,jr)]
    taps=linS(eqs,RR)
    rr=[u-dot(taps,[tau**j,y**j,xt**j])for j,u in enumerate(Tar(xt,hh[8]))]
    rows.append([*row(rr,ys),*taps])
    Ut=[ [j*p for j,p in enumerate(F)if j],None,F]
    Ut[1]=[z0]+Ut[0]
    uu=[[Pvalue(p,v)for v in (x,c,d)]for p in Ut]
    w8=wN[7]
    f0=hh
    fG=[h*lam(t0)*t0**3 for h,t0 in zip(hh,act)]
    f6=[t0**6 for t0 in act]
    P0=lambda x: z0
    P6=lambda x:x**7/7
    fins=[]
    for f,Jp in zip((f0,fG,f6),(P0,P0,P6)):
        Bas=fit([(dot(rows[i],f)-Jp(YS[i]))/hh[i]for i in range(1,7)],YS[1:7])
        rx=dot(rows[7],f)-Jp(y)-hh[7]*Pvalue(Bas,y)
        l0=linS(uu,[-rx*w8*Pvalue(p,xx[6])for p in Ut])[0]
        debt=dot(rows[8],f)-Jp(xt)-hh[8]*Pvalue(Bas,xt)-l0/wN[8]
        fins.append(debt)
    out.append(fins[2] if scalarfirst else fins[1])
    if not full:return out
    return out,dict(fins=fins,gs=gs0,ww=w,PP=XALL,act=act,s=s,k=k,A=rows,lam=lam,hn=hh,
                   s8=p8,d8=d8,old9=dee(eqs),gy=gy,hy=hy,hformula=b2+choose8*square(sd),gcoeff=[a2,b2,c2],gder=2*a2*hy+b2,
                   Ns=Ns,Nq=Nq,L6=L6,V=V,K=K,chi=chi,O=O,F=F,U=Ut,Ys=YS,xN=phys,wN=wN,gN=[*gs0,g9],eta=eta,
                   Jh=JJ,guard7=Pvalue(le,rho)-(1+le[2])*rho*rho,alloc=dee(uu))


def aearly(v,g3,g4,zero,one,JJ,jm,rr=None,uu=None):
    if rr is None:rr=one*2/3
    if uu is None:uu=one*3/4
    zs=[zero,one,rr,uu,v];g=[zero,one/6,g3,g4]
    P=[[zero],[zero],[one]]
    A=[[zero],[one/2,one/2]]
    def fit(vals,at):return Pdot(QL(at),vals)
    def ar(inp,at):return [dot(p,inp)for p in QL(at)]
    def scalar(k,i,j):
        return zs[i]**(j+1)/(j+1)+k*Pvalue(P[j],zs[i])
    def bias(i,j):
        return (dot(A[i],[p**j for p in zs])-zs[i]**(j+1)/(j+1))/g[i]
    def mark(i,j):
        return dot(A[i],[u*z**j for u,z in zip(g,zs)])/g[i]
    A.append(ar([scalar(g3,2,j)for j in range(3)],zs[:3]))
    P.append(fit([bias(i,3)for i in (1,2)],zs[1:3]))
    H=fit([mark(i,0)for i in (1,2)],zs[1:3])
    A.append(ar([scalar(g4,3,j)for j in range(4)],zs[:4]))
    err=dot(A[-1],g)-g4*Pvalue(H,uu)
    P.append(fit([bias(i,4)for i in (1,2,3)],zs[1:4]))
    SS=fit([mark(i,1)for i in (1,2,3)],zs[1:4])
    b5=lambda k:ar([scalar(k,4,j)for j in range(5)],zs)
    def gates(k):
        q=b5(k);wg=[*g,k]
        f0=dot(q,wg)-k*Pvalue(H,v)
        f1=dot(q,[z*p for z,p in zip(zs,wg)])-k*Pvalue(SS,v)
        return f0,f1-v*f0
    q0=gates(zero)[1]
    q1=gates(one)[1]-q0
    kk=-q0/q1
    # The third apparent quadratic factor cancels between the raw GY and vG tests.
    A.append(b5(kk));g.append(kk)
    l=psub(H,Pdot(P,fit(g[:4],zs[:4])))
    return [err,A[-1][-1]],(zs,g,P,H,SS,A,JJ,jm),(gates(kk)[0],Pvalue(l,v),q1)


from flint import arb,arb_mat,ctx
N=11
ctx.dps=355
Oa,Za=arb(1),arb(0)
class Jt:
    def __init__(v,x,d=None):
        v.x=x
        v.d=[Za]*N if d is None else d
    @staticmethod
    def cc(x):
        return x if isinstance(x,Jt)else Jt(x)
    def __neg__(v):
        return Jt(-v.x,[-d for d in v.d])
    def __add__(v,u):
        u=Jt.cc(u)
        return Jt(v.x+u.x,[a+b for a,b in zip(v.d,u.d)])
    __radd__=__add__
    def __sub__(v,u):
        return v+-Jt.cc(u)
    def __rsub__(v,u):
        return Jt.cc(u)+-v
    def __mul__(v,u):
        u=Jt.cc(u)
        return Jt(v.x*u.x,[a*u.x+v.x*b for a,b in zip(v.d,u.d)])
    __rmul__=__mul__
    def __truediv__(v,u):
        u=Jt.cc(u)
        assert u.x>0 or u.x<0
        a=v.x/u.x
        return Jt(a,[(d-a*b)/u.x for d,b in zip(v.d,u.d)])
    def __rtruediv__(v,u):
        return Jt.cc(u)/v
    def __pow__(v,n):
        if n==0:return Jt(Oa)
        assert n>=1
        return Jt(v.x**n,[n*v.x**(n-1)*a for a in v.d])
    def sqrt(v):
        assert v.x>0
        r=v.x.sqrt()
        return Jt(r,[d/(2*r)for d in v.d])
def square(x):
    if hasattr(x,"sqrt"):return x.sqrt()
    return x**.5
def boxjet(x,i):
    return Jt(x,[Oa if i==j else Za for j in range(N)])


def castQ(x):
    a,b=S.fraction(x)
    return arb(int(a))/int(b)
jt=[S.Poly(S.jacobi(j,1,1,2*X-1),X).monic().as_expr()for j in range(8)]
mu=lambda f:integ(X*(1-X)*f)
assert all(mu(p*X**k)==0 for j,p in enumerate(jt)for k in range(j))
mn=[mu(p*p)for p in jt];assert all(x>0 for x in mn)
Jp=[[castQ(S.Poly(f,X).nth(k))for k in range(j+1)]for j,f in enumerate(jt)]
Mnorm=list(map(castQ,mn))
gap=castQ(Q(".008874353185687"))
need=castQ(Q(".006"))
def nz(a):
    assert a>0 or a<0
    return a
def zero(a):
    assert a.contains(0)
def func(v,full=False):
    m,n,t,tau,e,a,b,c,d,v,y=v
    g,dt,delta=aearly(v,m,n,Za,Oa,Jp,Mnorm)
    fs,out=aframe([t,tau,Za,e,a,b,e*v-gap,c,d],y,dt,full=True,choose8=1)
    u=[*g,*fs[1:-1],out["fins"][0]-need,out["fins"][2]]
    assert len(u)==11
    return (u,out,delta)if full else u
seed=(
"0.176819889933750709068364663250422044519812733555438333967471792638189156666209426883886631401492740922718326704696705518",
"0.228454284745587742448438742850039030939158546971672150178446480832719532642285854879864732328573444675309229342885089257",
"6.11371755935939228646072500127722895215217514095526529609453622896799277242562754308818243173646410624560415618142246597",
"4.71252972216644454932439651825823251477524900400425426761909792325746461190673944118022552466498495137522333440351108809",
"0.213959858943100838246832007082485983979040208819445438564789381850507968548762453931706667797133197060272170420493236981",
"0.0736178714541622709691986437462681046147185959468528004605537975502169837256635554736103744775428436896094044800233644225",
"0.565263285699749763245740950835904872225119965999694290913934167857454813840781664985687388185811003745658262685960473093",
"0.770477569818603078505392854991156071862506196849100304923932628044593724181731101548308675873280211753594961672509650138",
"0.926138131382818399490540964199493945301364736997658890387991732701006841386968691482947766803992185725739720775905408931",
"1.28488805357793230439607457139097746462893604766380016265742880350857658758045552353715852742808454298576155929793121968",
"1.19722254624578712694152237958891473789474545884609310965132820228632323213970508159611054737552456216245925303310569308",
)
def seal():
    cen=[arb(a).mid()for a in seed]
    H=lambda v:arb_mat([r.d for r in func([boxjet(x,j)for j,x in enumerate(v)])])
    radius=arb("1e-60").upper()
    bb=[x+arb(0,radius)for x in cen]
    J=H(cen).inv()
    P=arb_mat([[J[i,j].mid()for j in range(N)]for i in range(N)])
    assert all(P[i,j].is_exact()for i in range(N)for j in range(N))
    E=arb_mat([[Oa if i==j else Za for j in range(N)]for i in range(N)])-P*H(bb)
    k=arb("1e-9")
    assert all(sum(abs(E[i,j])for j in range(N))<k for i in range(N))
    assert all(abs(z)+k*radius<radius for z in P*arb_mat([[p]for p in func(cen)]))
    nz(P.det())
    print("Eleven actual equations: outward dyadic contraction, including true scalar-six and exact H tether.")
    return bb
def audit(bb):
    m,n,t,tau,e,a,b,c,d,v,y=bb
    rr,o,guards=func(bb,True)
    for r in rr:zero(r)
    d5f,l5,q5=guards
    zero(d5f);nz(l5);nz(q5);nz(o["guard7"])
    a=bb[5]
    s=o["s"];nz(s)
    assert arb("1.2848")<v<arb("1.2850") and arb("6.113")<t<arb("6.115")
    assert arb("1.4e-7")<o["s8"]<arb("1.5e-7") and arb(".0177")<o["d8"]<arb(".0178")
    assert arb(".0011")<o["old9"]<arb(".0012")
    nz(o["alloc"]);nz(o["hformula"]);nz(o["gder"])
    xx=o["PP"];weights=o["ww"];xxN=o["xN"];ww=o["wN"];YY=o["act"]
    assert len(xx)==14
    for i,x in enumerate(xx):
        assert abs(o["lam"](x/e))>arb(".11")
        for u in xx[:i]:
            assert abs(x-u)>arb(".0082")
    assert all(abs(w)>arb("6e-7")for w in weights)
    zero(xxN[8]-(e*v-gap))
    hd=[w*h for w,h in zip(ww,o["hn"])]
    assert all(abs(h)>arb("1e-12")for h in hd[1:])
    for j in range(14):
        zero(dot(weights,[x**j for x in xx])-Oa/(j+1))
    for j in range(10):
        zero(dot(hd,[(x-Oa)*(x-b)*x**j for x in xxN]))
    defect=nz(dot(weights,[x**14 for x in xx])-Oa/15)
    zero(defect+sum(o["O"][j]/(j+1)for j in range(15)))
    print("All 14 scalar and 10 actual marked cardinal moments; true physical gaps > .0082, weights > 6e-7 in magnitude.")
    print("Strict scalar order-15 defect sign:",1 if defect>0 else -1)
    mat=o["A"];gs,NS,NQ=(o[k]for k in ("gN","Ns","Nq"))
    kk=0
    for i,row in enumerate(mat):
        h=hd[i];z=YY[i]
        ar=[e*ww[i]*q/nz(ww[j])for j,q in enumerate(row)]
        for j,p in enumerate(NS):
            zero(dot(ar,[w*t**j for w,t in zip(ww,YY)])
                 -e*(ww[i]*z**(j+1)/(j+1)+h*Pvalue(p,z)))
            kk+=1
        for j,p in enumerate(NQ):
            zero(dot(ar,[w*g*t**j for w,g,t in zip(ww,gs,YY)])-e*h*Pvalue(p,z))
            kk+=1
        r6=Pscale(o["L6"],-1)[:6]
        eps=sum(row[j]*Pvalue(o["L6"],YY[j])for j in range(6,i+1))
        U6=dot(r6,[z**(q+1)/(q+1)+o["hn"][i]*Pvalue(p,z)for q,p in enumerate(NS)])+eps
        zero(dot(ar,[w*t**6 for w,t in zip(ww,YY)])-e*ww[i]*U6)
        kk+=1
    assert kk==90
    J=[arb_poly(p)for p in o["Jh"]]
    xa,xb=[p(a)for p in J[5:8]],[p(b)for p in J[5:8]]
    C=[xa[(k+1)%3]*xb[(k+2)%3]-xa[(k+2)%3]*xb[(k+1)%3]for k in range(3)]
    nz(C[2]);nz(xa[1]);nz(xb[1])
    P,r=divmod(sum((p*j for p,j in zip(C,J[5:8])),arb_poly()),arb_poly([a*b,-a-b,Oa]))
    for w in r.coeffs():zero(w)
    P*=arb_poly([0,1])
    U=[arb_poly(q)for q in o["U"]]
    for f in U:
        w=P.integral()*f
        zero(sum(w[j]/(j+1)for j in range(len(w))))
    gamma=Pdot(QL(YY[1:6]),[P(x)/nz(h)for x,h in zip(xxN[1:6],o["hn"][1:6])])
    for x,y,h in zip(xxN[:11],YY[:11],o["hn"][:11]):
        zero(P(x)-h*Pvalue(gamma,y))
    g0=Pvalue(gamma,-1/s);g3=nz(gamma[4]/s)
    f,h6=o["fins"],e**6*C[2]
    zero(g0*f[0]+g3*f[1]-h6*f[2])
    assert arb("-.001048")<f[1]<arb("-.001047")
    for n,dg in ((11,5),(12,6)):
        mat0=arb_mat([[*[w*t**j for j in range(dg+1)],*[h*t**j for j in range(5)]]
            for w,h,t in zip(ww[:n],hd[:n],xxN[:n])])
        nz(mat0.det())
    print("All 90 original signed raw comparisons; true projected scalar-six debt zero and H debt exactly .006.")
    print("The independent old projection relation and both literal weighted input ranks replay.")
    return a,b,xxN



from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy
D0=Path(__file__).resolve().parents[1]/"dirk14-null-restore-fourth-delay-eight"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="68b41efd622862bbfca81638c0df6e04702331336d33ffb9eba29e70a5663cb2"
for line in M0.read_text().splitlines():
    h,name=line.split(maxsplit=1)
    assert sha256((D0/name).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()):
    OLD=runpy.run_path(str(D0/"replay.py"))
ctx.dps=355

def old_audit(a,b,nodes):
    def onebranch(p,lo,hi,n):
        assert (lo,hi)==("1.54","1.555") and p.degree()==2
        q=p[1]*p[1]-4*p[0]*p[2]
        assert q>0
        z=(-p[1]-q.sqrt())/(2*nz(p[2]))
        assert arb("1.529")<z<arb("1.530")
        zero(p(z));nz(p.derivative()(z))
        return z
    base=OLD["old_guard"]
    g=FunctionType(base.__code__,{**base.__globals__,"root":onebranch})
    nz(g((Oa-a)/(Oa-b),Oa-b,nodes[:-1]))
    print("Actual moved old eight: 72 component and 200 rooted comparisons; all non-anchor restore divisors live.")
    print("No full high ninth, tenth, forward restoration, or ordinary order-fourteen claim.")

if __name__=="__main__":
    old_audit(*audit(seal()))
