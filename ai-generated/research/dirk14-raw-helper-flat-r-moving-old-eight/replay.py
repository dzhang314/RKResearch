#!/usr/bin/env python3
"""Five-variable actual moving-old return with a literal eighth raw row."""
from fractions import Fraction
from itertools import permutations
from flint import arb as B, arb_mat, arb_poly, ctx
ctx.dps=220

def q(a): return B(str(a))
def sn(a):
    if a>0:return 1
    if a<0:return -1
    raise AssertionError(("non-strict outward sign", a))
def near(a):
    assert a.is_finite() and 0 in a and abs(a)<q("1e-42"), a

class D:
    def __init__(self,v,d=None):
        self.v=v if isinstance(v,B) else q(v)
        self.d=(q(0),)*5 if d is None else tuple(d)
    def __add__(a,b):
        b=b if isinstance(b,D) else D(b)
        return D(a.v+b.v,[u+v for u,v in zip(a.d,b.d)])
    __radd__=__add__
    def __neg__(a):return D(-a.v,[-d for d in a.d])
    def __sub__(a,b):return a+- (b if isinstance(b,D) else D(b))
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        b=b if isinstance(b,D) else D(b)
        return D(a.v*b.v,[u*b.v+a.v*v for u,v in zip(a.d,b.d)])
    __rmul__=__mul__
    def __truediv__(a,b):
        b=b if isinstance(b,D) else D(b)
        sn(b.v)
        h=a.v/b.v
        return D(h,[(u-h*v)/b.v for u,v in zip(a.d,b.d)])
    def __rtruediv__(a,b):return D(b)/a
    def __pow__(a,n):
        assert isinstance(n,int) and n>=0
        v=D(1)
        for i in range(n):v=v*a
        return v

def plus(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)for i in range(max(len(a),len(b)))]
def sc(a,u):return [u*x for x in a]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c
def prod(a):
    b=[D(1)]
    for c in a:b=mul(b,c)
    return b
def J(f):return [D(0),*[v/(i+1)for i,v in enumerate(f)]]
def ev(f,u):
    a=D(0)
    for b in f[::-1]:a=a*u+b
    return a
def fit(xs,vs):
    p=[D(0)]
    for i,t in enumerate(xs):
        f=prod([[-u,D(1)]for j,u in enumerate(xs)if i!=j])
        p=plus(p,sc(f,vs[i]/ev(f,t)))
    return p
def int0(f,k=0):
    return sum((c/(i+k+1)for i,c in enumerate(f)),D(0))
def det(A):
    d=D(0);n=len(A)
    for p in permutations(range(n)):
        t=D((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n)))
        for i in range(n):t=t*A[i][p[i]]
        d+=t
    return d
def solve(A,b):
    n=len(A)
    Z=det(A)
    sn(Z.v)
    return [det([[b[i] if j==k else A[i][j]for j in range(n)]for i in range(n)])/Z for k in range(n)]

def fun(k,e,eta,ao,so):
    one=D(1);zero=D(0)
    r=-(k*k-4*k+1)/(k*(k+1)); u=r*k
    hr=r**3/(36*(r-1));hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
    ell=3*(r-1)*(r-2)
    M=prod([[zero,one],[-r,one],[-u,one],[-one,one]])
    JM=J(M)
    K=fit([r,u],[-ev(JM,r)/hr,-ev(JM,u)/hu])
    beta=-ev(JM,one)/ev(K,one)
    p=fit([zero,r,u,one],[zero,hr,hu,beta])
    jp=J(p)
    V=fit([r,u],[ev(jp,r)/hr,ev(jp,u)/hu])
    pz=plus(p,sc(M,e))
    S=plus(V,sc(K,-e))
    jm=plus(J(pz),sc(mul(S,pz),-1))
    assert len(jm)==6
    # The other coefficients of this quotient are zero by the
    # uniform actual first-three theorem. This is checked separately
    # on the physical enclosure below, not inferred from a float fit.
    q1=jm[5];q0=jm[4]-q1*M[3]
    z=-q0/q1;w=-S[0]/S[1]
    hz=ev(pz,z)
    M5=mul(M,[-z,one])
    Hs=[hu,beta,hz]
    yy=[u,one,z]
    B1=fit(yy,[ev(J(M5),t)/h for t,h in zip(yy,Hs)])
    B2=fit(yy,[ev(J(J(pz)),t)/h for t,h in zip(yy,Hs)])
    nodes=[zero,eta*r,eta*u,eta,eta*z,one,one-so,one-ao*so]
    fs=[[-y,one]for y in nodes]
    core=prod(fs)
    B0=[[int0(core,j+i)for j in range(3)]for i in range(3)]
    Q3=[*solve(B0,[-int0(core,i+3)for i in range(3)]),one]
    coff=[]
    for i,y,h in [(2,u,hu),(3,one,beta),(4,z,hz)]:
        Bcast=prod([f for j,f in enumerate(fs)if j!=i])
        coff.append((y-w)*h/y*int0(mul(Bcast,Q3)))
    G6=[D(x) for x in ["1/429","-9/143","75/143","-25/13","45/13","-3","1"]]
    F0=(7*ao*ao-7*ao+2)*ev(G6,ao*so)-ao**4*(2*ao*ao-7*ao+7)*ev(G6,so)
    old_r=prod([a for i,a in enumerate(fs) if i!=1])
    ret=coff[0]*r/((r-w)*int0(mul(old_r,Q3)))
    Fr=ev(J(M5),r)-ret*ev(B1,r)
    out=[ev(B1,w),10**7*(coff[1]-coff[0]),10**7*(coff[2]-coff[0]),F0,1000*Fr]
    return out,locals()

def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),q(0))
def bound(a,b,c):
    assert a>q(b) and a<q(c),(a,b,c)
def ball(l,h):
    l,h=Fraction(l),Fraction(h)
    return B(str((l+h)/2),str((h-l)/2))
def iso(f,l,h):
    l,h=Fraction(l),Fraction(h)
    lo=sn(f(q(l))); assert lo==-sn(f(q(h)))
    sn(f.derivative()(ball(l,h)))
    for i in range(170):
        m=(l+h)/2
        if sn(f(q(m)))==lo:l=m
        else:h=m
    return ball(l,h)
def ls(A,b):
    M=arb_mat(A);sn(M.det())
    a=M.solve(arb_mat([[x]for x in b]))
    return [a[i,0]for i in range(len(b))]
def pr(a):
    f=arb_poly([1])
    for b in a:f*=b
    return f
def AP(a):return arb_poly([v.v for v in a])
centers=["0.5554225202866478339007314669137162426587023995819349584964931635735262763484523795552275412031953954246507614549941076252902253380993918233","-3.946843224719440074612385957053177900750110180265925081471766715446748953201780560121159278607938344780538434608953427204121864368902006206","0.5655623770963422985390774606245481641711643995928714452095320778554556167229938118370603019554707200288053089922400549342358197911204823246","1.865698373748423926142711109032442669880252686683157337243654403263540894621472284723426423694979766771538988211922777798737227245071006028","0.3455028269090013677311404519560905815414398231286049573813603746162750299428107921568134025667895696483389785859207540140680588292205223199"]
rad="1e-99"
def rigorous():
    I=[[q(int(i==j))for j in range(5)]for i in range(5)]
    X0=[D(s,I[i])for i,s in enumerate(centers)]
    f0,D0=fun(*X0)
    pre=arb_mat([[a.mid() for a in b.d]for b in f0]).inv()
    M=[[q(pre[i,j].mid().str(126,radius=False)) for j in range(5)]for i in range(5)]
    sn(arb_mat(M).det())
    X=[D(B(s,rad),I[i])for i,s in enumerate(centers)]
    f,H=fun(*X)
    for i in range(5):
        assert abs(dot(M[i],[a.v for a in f0]))<q(rad)/4
        err=[I[i][j]-dot(M[i],[a.d[j]for a in f])for j in range(5)]
        assert sum((abs(a)for a in err),q(0))<q("1/4")
    return H

def main(report=True):
    H0=rigorous()
    g=lambda a:H0[a].v
    eta,r,u,z,w,hr,hu,ht0,hz,ell=map(g,["eta","r","u","z","w","hr","hu","beta","hz","ell"])
    ht=2*ht0
    Y=arb_poly([0,1])
    eq=lambda a:near(a)
    # Head scalars at the three-variable common real root.
    M,K,pz,S,B1,B2=map(lambda a:AP(H0[a]),["M","K","pz","S","B1","B2"])
    e=g("e")
    h5=(Y-z)*M
    j5=h5.integral()
    q1,q0=g("q1"),g("q0")
    F=pz.integral()-S*pz-(q1*Y+q0)*M
    for a in F.coeffs():near(a)
    near(S(w));near(B1(w));near(B2(w))
    sn(q1);sn(S[1]);sn(1+S[1]);sn(hz)
    for a in [r,u,z,w,r-u,r-1,u-1,z-r,z-u,z-1,w-r,w-u,w-z,w-1,r-2*u,2*r-u]:sn(a)
    bound(w,".39979",".39981")
    ao,so=g("ao"),g("so")
    bound(ao,"1.86569","1.86571");bound(so,".34550",".34551")
    if report:print("A rigorous five-variable common root pays helper, both H cardinals, actual old orientation and immediate r return.")
    Q3=AP(H0["Q3"])
    rr=[iso(Q3,*box)for box in [(".00875",".00876"),(".12593",".12595"),(".88109",".88112")]]
    allx=[a.v for a in H0["nodes"]]+rr
    Yw=eta*w
    assert len(allx)==11
    for i,a in enumerate([*allx,Yw]):
        for b in [*allx,Yw][:i]: assert abs(a-b)>q(".001")
    L=pr([Y-a for a in allx])
    wgt=[]
    for i,a in enumerate(allx):
        K0=pr([Y-b for j,b in enumerate(allx)if j!=i])
        sn(K0(a))
        b=K0.integral()(1)/K0(a)
        sn(b);wgt.append(b)
    for j in range(14):
        near(dot(wgt,[a**j for a in allx])-q(1)/(j+1))
    adj=[]
    for i,y,h in [(2,u,hu),(3,q(1),ht0),(4,z,hz)]:
        U=allx[i];adj.append((U-Yw)*h*L.derivative()(U)*wgt[i]/U)
    amplitude=adj[0];sn(amplitude)
    near(adj[1]-amplitude);near(adj[2]-amplitude)
    new=[*allx[:5],allx[7],*allx[8:],Yw]
    B_old=(Y-1)*(Y-(1-so))
    Psi=pr([Y-a for a in new])
    def hp(a):
        v=B_old(a)*Psi.derivative()(a)
        sn(v)
        return amplitude*a/v
    xi=hp(Yw);sn(xi)
    for i,hh in [(2,hu),(3,ht0),(4,hz)]:near(hp(allx[i])-wgt[i]*hh)
    hr2=2*hp(allx[1])/wgt[1]-hr
    sn(hr2);sn(hr2-hr)
    if report:print("Three live simple real filler clocks, eleven live signed masses, all 14 scalar moments and the true raw H cofactor.")
    # Rebuild every literal physical head row under the new live signed weights.
    P=K+ell*(1+r+u)
    LM=-B1+z*K
    C=LM+(1+r+u)*P-ell*(r+u+r*u)
    T=lambda f:ell*f[3]+P*f[4]+C*f[5]
    E0=lambda f:6*((f(0)+f(1))/2-f.integral()(1))
    tar=lambda t,g,h,f:f.integral()(t)+g*E0(f)+h*T(f)(t)
    O,I=q(0),q(1)
    yy=[O,I,r,u,I,z]; gh=[O,I/6,O,O,-I/6,O]; hh=[O,O,hr,hu,ht,hz]
    powv=lambda j:[y**j for y in yy]
    def row(i,js,mark=False):
        M=[powv(j)[:i]for j in js]
        V=[tar(yy[i-1],gh[i-1],hh[i-1],Y**j)for j in js]
        if mark:M.append(gh[:i]);V.append(hh[i-1]+gh[i-1]/2)
        return ls(M,V)
    rows=[[O],[I/2,I/2],row(3,range(3)),row(4,range(4)),row(5,range(4),True),row(6,range(5),True)]
    a=ls([powv(j)for j in range(5)]+[gh],[O,O,O,ell,P(w),I])
    sn(a[2]);sn(a[5])
    col=[wgt[0],wgt[3]/2,wgt[1]/2,wgt[2],wgt[3]/2,wgt[4],O]
    clk=[*yy,w]
    HB=[h*b for h,b in zip(hh,col)]+[xi]
    GB=[g*b for g,b in zip(gh,col)]+[O]
    raw=[[O]*7 for i in range(7)]
    for i,d in enumerate(rows):
        for j,c in enumerate(d):raw[i][j]=eta*col[i]*c/col[j]
    for j,c in enumerate(a):raw[6][j]=eta*xi*c/col[j]
    act=lambda v:[dot(row,v)/eta for row in raw]
    for a,b,c in zip(act(GB),GB,HB):near(a-b/2-c)
    near(GB[1]+GB[4]);near(HB[1]+HB[4]-hp(eta))
    for j in range(6):
        VA=[b*(eta*y)**j for b,y in zip(col,clk)]
        comp=[dot(row,VA)-b*(eta*y)**(j+1)/(j+1)for row,b,y in zip(raw,col,clk)]
        td=[eta**(j+1)*(g*E0(Y**j)+h*T(Y**j)(t)) for g,h,t in zip(GB,HB,clk)]
        for i,(a,b) in enumerate(zip(comp,td)):
            if j==5 and i==2:sn(a-b)
            else:near(a-b)
        near(comp[1]+comp[4]-eta**(j+1)*hp(eta)*T(Y**j)(1))
    k=(Y-w)*pz-e*h5
    Q1=T(pz)-3*ht+S
    Q2=T(k)-3*ht*(1-w)+(Y-w)*S-B2-e*B1
    C0=[act([h*(y-w)**j if i<6 or j==0 else O for i,(y,h) in enumerate(zip(clk,HB))])for j in range(3)]
    for j,Q0 in enumerate([Q1,Q2]):
        for i,(a,b) in enumerate(zip(C0[j],[h*Q0(y)for h,y in zip(HB,clk)])):
            if j==1 and i==2:sn(a-b)
            else:near(a-b)
    for i,row in enumerate(raw):
        for j,a in enumerate([C0[0][i],C0[1][i]+w*C0[0][i],C0[2][i]+2*w*C0[1][i]+w*w*C0[0][i]]):
            near(dot(row,[y**j*h for y,h in zip(clk,HB)])-eta*a)
    sel=Y*(Y-1)*(Y-u)*(Y-z)
    vr=[row[2]*col[2]*sel(r)/eta for row in raw]
    xx=[u,I,z,w]
    vr=[vr[3]/HB[3],(vr[1]+vr[4])/(HB[1]+HB[4]),vr[5]/HB[5],vr[6]/HB[6]]
    vp=ls([[x**j for j in range(4)]for x in xx],vr)
    sn(vp[3])
    if report:
        print("The actual moved seven replay 42 D and 21 marked inputs at correct signed weights: first r still flat through W9 and transported r strictly cubic.")
    # Literal eighth r return with two genuine individually live r weights.
    br=wgt[1]/2
    beta_r=hp(allx[1])/wgt[1]
    near(beta_r-g("ret"))
    near(h5.integral()(r)+beta_r*T(h5)(r))
    h2=hr2
    sn(h2);sn(h2-hr)
    ys8=[*yy,r]
    hs8=[*hh,h2]
    g8=[*gh,O]
    cond=[[y**j for y in ys8]for j in range(5)]+[g8,[(y-w)*h for y,h in zip(ys8,hs8)]]
    bb=[tar(r,O,h2,Y**j)for j in range(5)]+[h2,2*beta_r*Q2(r)-C0[1][2]/br]
    a8=ls(cond,bb)
    for aa,b in zip(cond,bb):near(dot(a8,aa)-b)
    ids=[0,1,2,3,4,5,7]
    cols8=[*col,br]
    stages=[*clk,r]
    G8=[*GB,O]
    H8=[*HB,br*h2]
    raw8=[[*a,O]for a in raw]
    rr8=[O]*8
    for i,v in zip(ids,a8):rr8[i]=eta*br*v/cols8[i]
    rr8[6]=eta*br*(h2*Q1(r)-dot(a8,hs8))/xi
    sn(rr8[6]);sn(rr8[7])
    raw8.append(rr8)
    assert all(raw8[i][j]==0 for i in range(8)for j in range(i+1,8))
    act8=lambda v:[dot(a,v)/eta for a in raw8]
    for a,b,c in zip(act8(G8),G8,H8):near(a-b/2-c)
    near(H8[2]+H8[7]-hp(allx[1]))
    near(cols8[2]+cols8[7]-wgt[1])
    for j in range(6):
        t=[b*(eta*y)**j for b,y in zip(cols8,stages)]
        D8=[dot(a,t)-b*(eta*y)**(j+1)/(j+1)for a,b,y in zip(raw8,cols8,stages)]
        aim=[eta**(j+1)*(g*E0(Y**j)+h*T(Y**j)(y))for g,h,y in zip(G8,H8,stages)]
        d=[a-b for a,b in zip(D8,aim)]
        if j==5:
            sn(d[2]);sn(d[7]);near(d[2]+d[7])
            for i in [0,1,3,4,5,6]:near(d[i])
        else:
            for x in d:near(x)
    Bm=[act8([h*(y-w)**j if i!=6 or j==0 else O for i,(y,h) in enumerate(zip(stages,H8))])
        for j in range(3)]
    for a,b in zip(Bm[0],[h*Q1(y)for h,y in zip(H8,stages)]):near(a-b)
    d=[a-b for a,b in zip(Bm[1],[h*Q2(y)for h,y in zip(H8,stages)])]
    sn(d[2]);sn(d[7]);near(d[2]+d[7])
    for i in [0,1,3,4,5,6]:near(d[i])
    for i,a in enumerate(raw8):
        for j,v in enumerate([Bm[0][i],Bm[1][i]+w*Bm[0][i],Bm[2][i]+2*w*Bm[1][i]+w*w*Bm[0][i]]):
            near(dot(a,[y**j*h for y,h in zip(stages,H8)])-eta*v)
    if report:
        print("Actual chronological eighth r return: both signed weights and distinct heights live; genuine helper tap and self live.")
        print("All 48 original raw D0..D5 and 24 marked entries replay; the true r-pair outstanding low differences cancel only on pooling.")
        print("No true W7 output, old forward restores, further rows or overall order are claimed here.")
    return locals()

if __name__=="__main__":
    main()
