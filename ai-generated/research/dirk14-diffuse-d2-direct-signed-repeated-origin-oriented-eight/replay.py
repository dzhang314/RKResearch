#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy

ROOT=Path(__file__).resolve().parents[1]

def dep(name, h):
    a=ROOT/name
    m=a/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==h
    for ln in m.read_text().splitlines():
        hh,fn=ln.split(maxsplit=1)
        assert sha256((a/fn).read_bytes()).hexdigest()==hh
    with redirect_stdout(StringIO()) as cap:
        d=runpy.run_path(str(a/"replay.py"),run_name="__main__" if (a/"expected.txt").is_file() else "<run_path>")
    if (a/"expected.txt").is_file():
        assert cap.getvalue()==(a/"expected.txt").read_text()
    return d

PRE=dep("dirk14-diffuse-d2-direct-signed-repeated-origin-quadratic-eight",
        "1353c95a221b116f6f5491854a3076a4f988541642740bab160cfb665141fd6c")
for k in ("S","Q","Y","X","poly","prim","hull","dot","integ","Sprod"):
    globals()[k]=PRE[k]
Z=Q(0)
OLD=dep("dirk14-null-restore-fourth-delay-eight",
        "68b41efd622862bbfca81638c0df6e04702331336d33ffb9eba29e70a5663cb2")

def orientation_polynomial():
    a,b=S.symbols("a b")
    J=[S.Poly(S.jacobi(j,1,1,2*X-1),X).monic().as_expr()for j in (5,6,7)]
    fa=[j.subs(X,a)for j in J]; fb=[j.subs(X,b)for j in J]
    c=[fa[(j+1)%3]*fb[(j+2)%3]-fa[(j+2)%3]*fb[(j+1)%3] for j in range(3)]
    H=(X-a)*(X-b)
    nu=S.QQ.poly_ring(a,b)
    pp,rem=S.div(sum(x*y for x,y in zip(c,J)),H,X,domain=nu)
    assert rem==0
    ps=X*pp
    F=poly(((X-1)*H)**2,X)
    ch=integ(prim(ps,X)*F)
    q,rem=S.div(S.Poly(ch,a,b),S.Poly(a-b,a,b))
    assert rem.is_zero
    return a,b,q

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
def normalization():
    zs=list(map(Q,(0,1,"2/3","3/4","6/5")))
    LL=[S.Matrix([[z**j for z in zs[:k]]for j in range(k)]).inv().tolist()for k in (3,4,5)]
    FF=hull(zs)
    weights=[]
    for nodes in (zs[1:3],zs[1:4],[*zs[1:],Z]):
        basis=[S.div(S.div(hull(nodes),Y-z,Y)[0],hull(nodes).diff(Y).subs(Y,z),Y)[0]for z in nodes]
        assert all(b0.subs(Y,t)==int(t==z)for z,b0 in zip(nodes,basis)for t in nodes)
        weights.append([Pcoeff(p,Y)for p in basis])
    JJ=[S.Poly(S.jacobi(k,1,1,2*X-1),X).monic().as_expr()for k in range(8)]
    norms=[integ(X*(1-X)*p*p)for p in JJ]
    aa,bb,ch=orientation_polynomial()
    expr,rem,dic=S.symmetrize(ch.as_expr(),[aa,bb],formal=True)
    assert not rem
    cp=S.Poly(expr,*[k for k,v in dic]).terms()
    return zs,LL,weights,Pcoeff(FF,Y),[Pcoeff(p,X)for p in JJ],norms,cp
RAW=normalization()
def cast(C,k):
    if isinstance(k,list):
        return [cast(C,v)for v in k]
    if isinstance(k,tuple):
        return tuple(cast(C,v)for v in k)
    return C(k)
def frame(C, v, y, eta, tail, full=False):
    zs,LL,ww,F,JJ,norms=cast(C,RAW[:-1])
    cp=[(ind,C(p))for ind,p in RAW[-1]]
    es=C(Q(1,7));one=C(Q(1));zero=C(Q(0))
    g0=one/(6*(1-v));Rg=[zero,-g0*v,g0]
    r=lambda y:Pvalue(Rg,y)
    lax=[one,-one/v]; lam=lambda y:Pvalue(lax,y)
    A=[[zero],[one/2,one/2]]
    g=[r(z)for z in zs]+[es]
    ps=[[zero],[zero],[one]]
    def add(k):
        yy=zs[k-1]
        raw=[yy**(j+1)/(j+1)+g[k-1]*Pvalue(p,yy)for j,p in enumerate(ps)]
        A.append([dot(w,raw)for w in LL[k-3]])
    def bias(j,i,z):
        return (dot(A[i],[t**j for t in z])-z[i]**(j+1)/(j+1))/g[i]
    for j in (3,4):
        add(j)
        ps.append(Pdot(ww[j-3],[bias(j,i,zs)for i in range(1,j)]))
    add(5)
    A.append([*[dot(w,[es*p[0]for p in ps])for w in LL[2]],zero])
    zz=[*zs,zero];t=5*v/3; d7=t/8
    Pn=[Ptimes(lax,p)for p in ps]
    dpf=lambda j,ts: Pdot(ww[2],[lam(ts[i])*bias(j,i,ts)for i in range(1,6)])
    Pn.append(dpf(5,zz))
    PF=lambda f:Pdot(Pn,f)
    K5=PF(F)
    gt=lam(t)*(d7*Pvalue(F,t)-Pvalue(Pprim(F),t))/Pvalue(K5,t)
    Dt=gt-r(t)
    g.append(gt)
    r6=-t*Dt/(24*es)
    zz.append(t)
    A.append([*[dot(w,[t**(j+1)/(j+1)+gt*Pvalue(p,t)/lam(t)-d7*t**j for j,p in enumerate(Pn[:5])])for w in LL[2]],r6,d7])
    A[6][0]-=r6
    p6=dpf(6,zz[:6])
    Pn.append(Psum(p6,Pscale(F,(lam(t)*bias(6,6,zz)-Pvalue(p6,t))/Pvalue(F,t))))
    FF=[F,[zero,*F]]
    ss=[]
    for f in FF:
        cf=Pvalue(f,t)/(20*t*Dt)
        af=cf*y**3+v*Pvalue(PF(f),y)
        bf=y*(y-t)*Pvalue(f,y)/5-(y-v)*(Pvalue(Pprim(f),y)+g0*cf*y**4)
        ss.append((af,bf))
    gy=-ss[0][1]/ss[0][0]
    q8=ss[1][0]*gy+ss[1][1]
    head0=[*zs[1:],t,y]
    gs=[*g[1:5],gt,gy]
    l=[lam(u)/(b*Sprod(u-w for j,w in enumerate(head0)if j!=i))for i,(b,u) in enumerate(zip(gs,head0))]
    xh=[eta*u for u in head0]
    jk=[dot(l,[Pvalue(p,s)for s in xh])for p in JJ[:7]]
    D=Pdot(JJ[:6],[a/b for a,b in zip(jk,norms)])
    dc=D[5];V=Pscale(D,one/dc); RK=-eta**5/dc
    sa,sb=tail[:2]
    sigma,pi=sa+sb,sa*sb
    chi=sum(p*sigma**int(i)*pi**int(j)for (i,j),p in cp)
    eq=[q8,jk[6],*[Pvalue(V,z)for z in tail],10**13*chi]
    if not full:return eq
    Dy=gy-r(y);d8=y*(y-t)/(5*(y-v))
    y7=y**3*Dy/(20*t*(y-v)*Dt)
    y6=((Pvalue(Pprim(Rg),y)/r(y)-d8)*Dy-y7*Dt)/es
    inter=[y**(j+1)/(j+1)+gy*Pvalue(p,y)/lam(y)-y7*t**j-d8*y**j for j,p in enumerate(Pn[:5])]
    row8=[dot(w,inter)for w in LL[2]]
    row8[0]-=y6
    A.append([*row8,y6,y7,d8])
    zz.append(y);g.append(gy)
    marks=[]
    for j in range(3):
        p=[zero]*j+Rg
        marks.append(Psum(PF(p),Pscale(Pprim(p)[1:],-one/(g0*v))))
    return eq,dict(A=A,zz=zz,g=g,marks=marks,Pn=Pn,Rg=Rg,lax=lax,V=V,K=RK,
                   y7=y7,y6=y6,d8=d8,Dt=Dt,Dy=Dy,dc=dc,J=JJ,chi=chi)


from flint import arb, arb_mat, arb_poly, ctx
N=8
ctx.dps=200
def B(x):
    n,d=S.fraction(x)
    return arb(int(n))/int(d)
Zb,Ib=B(0),B(1)
class Jet:
    def __init__(self,x,d=None):
        self.x=x
        self.d=[Zb]*N if d is None else d
    @staticmethod
    def lift(x):
        return x if isinstance(x,Jet) else Jet(x)
    def __neg__(u):
        return Jet(-u.x,[-p for p in u.d])
    def __add__(u,v):
        v=Jet.lift(v)
        return Jet(u.x+v.x,[a+b for a,b in zip(u.d,v.d)])
    __radd__=__add__
    def __sub__(u,v):
        return u+-Jet.lift(v)
    def __rsub__(u,v):
        return Jet.lift(v)+-u
    def __mul__(u,v):
        v=Jet.lift(v)
        return Jet(u.x*v.x,[a*v.x+u.x*b for a,b in zip(u.d,v.d)])
    __rmul__=__mul__
    def __truediv__(u,v):
        v=Jet.lift(v)
        assert v.x>0 or v.x<0
        q=u.x/v.x
        return Jet(q,[(a-q*b)/v.x for a,b in zip(u.d,v.d)])
    def __rtruediv__(u,v):
        return Jet.lift(v)/u
    def __pow__(u,n):
        if n==0:return Jet(Ib)
        assert n>=1
        return Jet(u.x**n,[n*u.x**(n-1)*a for a in u.d])

def nz(x):
    assert x>0 or x<0
    return x
def eqz(x):
    assert x.contains(0)
def makeF(xs,j=False,full=False):
    if j:
        xs=[Jet(x,[Ib if i==k else Zb for i in range(N)])for k,x in enumerate(xs)]
    out=frame(B,*xs[:3],xs[3:],full)
    if j:
        out=arb_mat([r.d for r in out])
    return out

CENTERS=(
    ".1584803929718198276262639995305754566886916330508669170110440945716817768782526600558482323560057496453685694",
    ".1190888679802411051163753746516338535738556791443828051193886697482155564096753713108600812175038957780923895",
    ".5745337113526817871378807523233140811904950846825164900887196905850361105579719555281199311675917111249887321",
    ".2053945570060253033522030233147301574488917825429557800916361957445271727743434455247085466324115263583502973",
    ".3927470197481623037482873834976983340533781056129312155921835402081995114478571623153347715972844054267966106",
    ".6006856164685763711735991283741997563487629852511162121564060935894603735685598372585279255093122366409337951",
    ".7928071418189999116605583291198228705508457578202535019383817946045744182823513952516041647751588699000220589",
    ".9346968128564498277080021684542691186715475398658572894916824154526625395593061514321823101821493267338347431",
)
def contraction():
    center=[arb(s).mid()for s in CENTERS]
    # Arb midpoint and radius are dyadic; use the same exact radius in all checks.
    rr=arb("1e-60").upper()
    box=[x+arb(0,rr)for x in center]
    d0=makeF(center,True).inv()
    P=arb_mat([[d0[i,j].mid()for j in range(N)]for i in range(N)])
    assert all(P[i,j].is_exact()for i in range(N)for j in range(N))
    nz(P.det())
    E=arb_mat([[Ib if i==j else Zb for j in range(N)]for i in range(N)])-P*makeF(box,True)
    cap=arb("1e-10")
    assert all(sum(abs(E[i,j])for j in range(N))<cap for i in range(N))
    assert all(abs(t)+cap*rr<rr for t in P*arb_mat([[s]for s in makeF(center)]))
    return box

def audit(box):
    v,y,eta,a,b,c,d,f=box
    allx=box[3:];rs,O=makeF(box,full=True)
    for p in rs:eqz(p)
    A,gs,ys,Pn,marks,lam,J=(O[k]for k in ("A","g","zz","Pn","marks","lax","J"))
    assert O["Dt"]>arb(".0003") and O["Dy"]>arb(".0008")
    assert all(abs(O[j])>arb(".0002")for j in ("y7","y6","d8"))
    proper=[eta*ys[i]for i in (1,2,3,4,6,7)]
    xx=[Zb,Ib,*proper,*allx]
    assert len(xx)==13 and all(Zb<x<Ib for x in xx[2:])
    for i,x in enumerate(xx):
        assert abs(Pvalue(lam,x/eta))>arb(".24")
        for zz in xx[:i]:assert abs(x-zz)>arb(".009")
    def hull0(xxs):
        return Sprod(arb_poly([-p,Ib])for p in xxs)
    Om=hull0(xx)
    Om0=arb_poly([Zb,-Ib,Ib])*hull0(proper)*arb_poly(O["V"])
    for j in range(14):eqz(Om[j]-Om0[j])
    def j0(p,n=0):
        return sum((p[j]/(j+1+n)for j in range(len(p))),Zb)
    eqz(j0(Om))
    Ip=arb_poly([sum((Om[k]/(k-j)for k in range(j+1,14)),Zb)for j in range(13)])
    dO=Om.derivative()
    W=[nz(Ip(x))/nz(dO(x))for x in xx]
    K=nz(O["K"])
    H=[K/nz(dO(x))if i not in (1,9)else Zb for i,x in enumerate(xx)]
    for i,j in zip(range(2,8),(1,2,3,4,6,7)):
        eqz(Ip(xx[i])*gs[j]-K*Pvalue(lam,ys[j]))
    wRe=H[0]/nz(gs[5])
    w=[W[0]-wRe,*W[2:6],wRe,*W[6:8],*W[10:13],W[8]]
    hs=[Zb,*H[2:6],H[0],*H[6:8],*H[10:13],H[8]]
    xN=[*[eta*y0 for y0 in ys],c,d,f,a]
    assert len(w)==len(xN)==12
    assert all(abs(z)>arb(".000035")for z in [*w,W[1],W[9]])
    print("All 14 physical scalar shares live with magnitude > .000035; 13 numerical sites in [0,1] with gaps > .009.")
    for j in range(14):
        eqz(dot(W,[x**j for x in xx])-Ib/(j+1))
    for j in range(10):
        eqz(dot(H,[(x-Ib)*(x-b)*x**j for x in xx]))
    defect=nz(-j0(Om,1))
    eqz(dot(W,[x**14 for x in xx])-Ib/15-defect)
    print("All 14 original scalar and 10 marked cardinal moments; scalar order-15 defect sign:",1 if defect>0 else -1)
    for i in range(8):
        m=[eta*w[i]*t/nz(w[j])for j,t in enumerate(A[i])]
        hi=hs[i];yi=ys[i]
        for j,p in enumerate(Pn):
            eqz(dot(m,[q*t**j for q,t in zip(w,ys)])-eta*(w[i]*yi**(j+1)/(j+1)+hi*Pvalue(p,yi)))
        for j,p in enumerate(marks):
            eqz(dot(m,[q*h*t**j for q,h,t in zip(w,gs,ys)])-eta*hi*Pvalue(p,yi))
    print("All 80 literal signed raw row comparisons replay on the certified moved old orientation.")
    jj=[arb_poly(p)for p in J]
    ff=hull0([Ib,a,b])**2
    U=[ff.derivative(),arb_poly([Zb,Ib])*ff.derivative(),ff]
    xa,xb=[p(a)for p in jj[5:8]],[p(b)for p in jj[5:8]]
    cc=[xa[(j+1)%3]*xb[(j+2)%3]-xa[(j+2)%3]*xb[(j+1)%3]for j in range(3)]
    nz(cc[2]);nz(xb[1])
    ps,rm0=divmod(sum((p*j for p,j in zip(cc,jj[5:8])),arb_poly()),hull0([a,b]))
    for z in rm0.coeffs():eqz(z)
    ps*=arb_poly([Zb,Ib])
    ps_j=ps.integral()
    for u in U:eqz(j0(ps_j*u))
    for nx,pdeg in ((11,5),(12,6)):
        piv=arb_mat([[*[ww*x**j for j in range(pdeg+1)],*[hh*x**j for j in range(5)]]
                      for x,ww,hh in zip(xN[:nx],w[:nx],hs[:nx])])
        nz(piv.det())
    nz(arb_mat([[p(x)for x in (c,d,f)]for p in U]).det())
    print("True projected old orientation; both literal weighted input squares and the three-site allocation pivot are live.")
    return a,b,O,xN,w,hs,ff,U
ctx.dps=200
def root_old(f,lo,hi,n):
    assert(lo,hi)==("1.54","1.555") and f.degree()==2
    c,b,a=f[0],f[1],nz(f[2])
    disc=b*b-4*a*c
    assert disc>0
    r=(-b-disc.sqrt())/(2*a)
    assert arb("1.156")<r<arb("1.157")
    nz(f.derivative()(r));eqz(f(r))
    return r
def real_old(point):
    a,b,O0,xN,w,hs,f,U=point
    o=OLD["old_guard"]
    D=FunctionType(o.__code__,{**o.__globals__,"root":root_old})
    r=D((Ib-a)/(Ib-b),Ib-b,xN[:-1])
    assert arb("1.156")<r<arb("1.157")
    print("Actual old eight: live dirty-root choice, 72 component and 200 rooted checks, and nonzero a priori restoration divisors.")
    print("No projected ninth, forward restorations, or ordinary order-fourteen claim.")
if __name__=="__main__":
    real_old(audit(contraction()))
