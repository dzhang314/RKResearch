"""A retained bad scalar site in a genuine strict eleven-stage dense-six inlet.
The same real algebraic root controls the old bank, the seven off-site
actuators, and the physically separate eighth actuator."""
from flint import arb,arb_series,arb_poly,fmpq,ctx
from fractions import Fraction
from math import prod
from hashlib import sha256
from pathlib import Path
from functools import lru_cache
import json,os
HERE=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",HERE.parent))
old=repo/'erk11-fourteen-joint-positive-shifts'/'opening.json'
assert sha256(old.read_bytes()).hexdigest()=='cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8'
ctx.prec=1150;ctx.cap=2
Z,O=arb(0),arb(1)
def rat(s):
    a=Fraction(str(s));return fmpq(a.numerator,a.denominator)
def q(s):return arb(rat(s))
def nz(a):
    assert 0 not in (a[0] if isinstance(a,arb_series) else a),a
    return a
def div(a,b):return a/nz(b)
def ck(a):
    assert 0 in a and a.rad()<arb('1e-60'),a
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def pv(a,x):
    n=0*x
    for t in reversed(a):n=n*x+t
    return n
def integ(p,x):return x*pv([a/(k+1) for k,a in enumerate(p)],x)
def sumv(a,b):return [x+y for x,y in zip(a,b,strict=True)]
def scale(a,k):return [x*k for x in a]
def nodes(xs):
    p=arb_poly([1])
    for t in xs:p*=arb_poly([-t,1])
    return p
def dot(x,y):return sum((a*b for a,b in zip(x,y,strict=True)),Z)
def weights(xs):
    ans=[]
    for i,t in enumerate(xs):
        a=nodes(xs[:i]+xs[i+1:]);ans.append(div(a.integral()(O),a(t)))
    return ans
def dg(x):return -1 if nz(x)<0 else 1
def minsep(a):return min(abs(x-y).lower() for i,x in enumerate(a) for y in a[:i])
t1=(q('5/11')+2*arb(15).sqrt()/33).sqrt()
t2=(q('5/11')-2*arb(15).sqrt()/33).sqrt()
JJ=[(1-t1)/2,(1-t2)/2,O/2,(1+t2)/2,(1+t1)/2];z,y=JJ[1],JJ[3];rho=z
J=nodes(JJ);Dr=nodes([JJ[k] for k in (0,2,4)])
# x* is determined by the positive radical of I_y h_B . h_A - I_y h_A . h_B
def shape(theta):
    a=div(12*theta**2-45*theta+40,15*(theta-2)**2);v=theta*a;b=div(2,theta)
    omega=v**3*(3*v*v-15*v+20)/16
    gs=[[0,2,-6,4,0,0],[0,0,3,-8,5,0],[0,0,0,4,-10,6]]
    pp=[0,-1,1,0,0,0]; lf=lambda p:pv(p,a)-omega*pv(p,b)
    l0,l1,l2=map(lf,gs);sig=div(l1,l0)
    un=sumv(gs[1],scale(gs[0],-sig))
    h0=sumv(pp,scale(gs[0],-div(lf(pp),l0)));h1=sumv(gs[2],scale(gs[0],-div(l2,l0)))
    H=[sumv(h,scale(un,-div(pv(h,sig),pv(un,sig)))) for h in (h0,h1)]
    Y=y/rho
    m=lambda t:[integ(h,t) for h in H]
    hh=sumv(scale(H[0],m(Y)[1]),scale(H[1],-m(Y)[0]))
    # top-down division by t(t-1)(t-sigma)
    d2=hh[5];d1=hh[4]+(1+sig)*d2;d0=hh[3]+(1+sig)*d1-sig*d2
    ds=d1*d1-4*d2*d0
    assert (ds[0] if isinstance(ds,arb_series) else ds)>0
    x=div(-d1+ds.sqrt(),2*d2)
    A,B=rho*sig,rho*x
    def j(T):return prod((T-u for u in JJ),start=1)
    M=[m(T) for T in (sig,x,1)]
    val=sumv(scale(M[1],div(1,B*j(B))),scale(M[0],-div(1,A*j(A))))
    return det(M[2],val),sig,H,x,un
def cross():
    a,b=rat('.94912946642'),rat('.94912946646')
    box=lambda a,b:arb((a+b)/2,(b-a)/2)
    fa,fb=[dg(shape(arb(v))[0]) for v in (a,b)]
    assert fa==-fb
    for j in range(570):
        if j==70:
            df=shape(arb_series([box(a,b),O],2))[0][1];assert dg(df)==fb
        m=(a+b)/2
        if dg(shape(arb(m))[0])==fa:a=m
        else:b=m
    box=box(a,b);ck(shape(box)[0])
    return box,fa,fb,df
def head(emit):
    th,s1,s2,der=cross()
    _,sig,H,x0,un=shape(th);Y=y/rho
    inp=json.loads(old.read_bytes())
    def read(e):return div(pv([arb(fmpq(t)) for t in e[0]],th),pv([arb(fmpq(t)) for t in e[1]],th))
    for s in inp['pivots']:nz(read(s))
    rows=[[read(e)/th for e in row] for row in inp['A']]
    DE=[[read(e)*th**j for e in row] for j,row in enumerate(inp['Pi'])]
    def at(D,t):return [pv(f,t) for f in zip(*D,strict=True)]
    def intc(D,t):return [integ(f,t) for f in zip(*D,strict=True)]
    rows.append(intc(DE,sig))
    contrast=lambda D,t:[-v for v in at(D,t)]+[O]
    def add(D,f,v):return [sumv(w,scale(v,f[j])) for j,w in enumerate(D)]
    D9=add([row+[Z] for row in DE],scale(un[:5],1/nz(pv(un,sig))),contrast(DE,sig))+[[Z]*9]
    ea,eb=[pv(h,x0) for h in H];ya,yb=[pv(h,Y) for h in H];minor=nz(ea*yb-eb*ya)
    # The canonical two contrasts and their dual H basis, on 11 actual rows.
    qx=contrast(D9,x0);qy=contrast(D9,Y)
    qxx=qx+[Z];qyy=qy[:-1]+[Z,O]
    qa=scale(sumv(scale(qxx,yb),scale(qyy,-eb)),1/minor)
    qb=scale(sumv(scale(qxx,-ya),scale(qyy,ea)),1/minor)
    Cx=sumv(scale(H[0],yb/minor),scale(H[1],-ya/minor))
    rows.append(intc(D9,x0));rows.append(sumv(intc(D9,Y)+[Z],scale(qx,integ(Cx,Y))))
    D=add(add([w+[Z,Z] for w in D9],H[0],qa),H[1],qb)
    # Dilation changes A and primitive discrepancies by rho, D_j by rho^(-j).
    rows=[scale(w,rho) for w in rows];D=[scale(w,1/rho**j) for j,w in enumerate(D)]
    A,B=rho*sig,rho*x0;oldsites=[Z,z,A,B,y]; inds=[0,7,8,9,10];bad=[A,B,z];mu=[scale([integ(f,u/rho) for f in H],rho) for u in bad]
    assert minsep(oldsites+[O])>q('.07')
    for i,c in zip(inds,oldsites):
        ck(sum(rows[i])-c)
        for j,d in enumerate(at(D,c)):ck(d-int(i==j))
        R=sumv(intc(D,c),scale(rows[i]+[Z]*(11-i),-1))
        if i in (0,10):
            for d in R:ck(d)
        else:
            m=mu[bad.index(c)];t=sumv(scale(qa,m[0]),scale(qb,m[1]))
            for d,v in zip(R,t):ck(d-v)
            nz(max(map(abs,R)))
    for i,u in enumerate(mu):
        for v in mu[:i]:nz(det(u,v))
    @lru_cache(None)
    def grade(t):return 1+sum(grade(s) for s in t)
    @lru_cache(None)
    def gamma(t):return grade(t)*prod(map(gamma,t))
    @lru_cache(None)
    def phi(t):
        cs=[phi(u) for u in t]
        return [prod((dot(r,u[:len(r)]) for u in cs),start=O) for r in rows]
    trees=[(1,())]
    def grow(n,j):
        if n==0:yield ()
        for i in range(j,len(trees)):
            k,u=trees[i]
            if k>n:break
            for ss in grow(n-k,i):yield (u,)+ss
    Q=[];H7=[];bas=[qa,qb];c0=sum(rows[8])
    for n in range(1,8):
        if n>1:trees.extend((n,t) for t in list(grow(n-1,0)))
        for m,t in trees:
            if m!=n:continue
            w=phi(t);g=O*n/gamma(t)
            if n<=6:
                for j,r in enumerate(D):ck(dot(r,w)-(g if j==n-1 else 0))
                for i,c in zip(inds[-2:],oldsites[-2:]):ck(w[i]-g*c**(n-1))
            if n<=5:
                for d in bas:ck(dot(d,w))
            if n==6:Q.append([dot(d,w) for d in bas])
            if n==7:
                ck(w[-1]-g*y**6)
                if all(grade(u)<=5 for u in t):
                    f=arb_poly([-dot(row,w) for row in D]+[g]);r=nodes(oldsites)
                    for c in oldsites:ck(f(c))
                    A0,R0=divmod(f,r)
                    for e in R0.coeffs():ck(e)
                    H7.append([A0[0],A0[1]])
    assert len(trees)==85 and len(Q)==20
    for ww in (Q,H7):assert any(0 not in det(u,v) for i,u in enumerate(ww) for v in ww[:i])
    if emit:
        print('simple old opening crossing: endpoint signs',s1,s2,'derivative sign',dg(der),'theta',th.str(14))
        print('actual old sites (physical chronology)',*[t.str(12) for t in oldsites])
        print('all original 85 trees through grade seven replayed; true dense-six, two safe seventh shapes, two actual source modes, three bad sites')
    return rows,D,qa,qb,oldsites,bad,mu
def solve(M,b):
    K=[r[:]+[t] for r,t in zip(M,b,strict=True)]; m=len(K[0])-1
    piv=[];ming=arb(10**20)
    for j in range(m):
        k=len(piv); which=[i for i in range(k,len(K)) if 0 not in K[i][j]]
        if not which:continue
        i=max(which,key=lambda i:abs(float(K[i][j].mid())));K[k],K[i]=K[i],K[k]
        p=nz(K[k][j]);ming=min(ming,abs(p).lower());K[k]=scale(K[k],1/p)
        for i in range(k+1,len(K)):K[i]=sumv(K[i],scale(K[k],-K[i][j]))
        piv.append(j)
    for r in K[len(piv):]:ck(r[-1])
    x=[Z]*m
    for r,j in reversed(list(zip(K,piv))):x[j]=r[-1]-dot(r[:-1],x)
    for r,t in zip(M,b):ck(dot(r,x)-t)
    return x,len(piv),ming
def attach(emit=False):
    A,D,qa,qb,osites,bad,mu=head(emit);a,b,z=bad;K=nodes(osites);S=nodes([a,b]);K2=nodes([Z,y])
    off=[q(k) for k in ('3/50','19/100','21/50','11/20','81/100','93/100','1')]
    c=off[:2]+[z]+off[2:];N=nodes(off);N6=nodes(off[:-1]);N8=N*nodes([z]);T=arb_poly([1,-1])
    vals=weights(osites+off);o=vals[:5];lam=vals[5:]
    # Keep two separate ordinary masses at z, as well as two unequal physical rows at z.
    W=o[1];lraw=3*W/7;o[1]-=lraw;la=lam[:2]+[lraw]+lam[2:];assert min([abs(e).lower() for e in o+la])>q('.001')
    Bscalar=[Z]*11
    for j,w in zip([0,7,8,9,10],o):Bscalar[j]=w
    for m in range(12):ck(dot(vals,[u**m for u in osites+off])-O/(m+1))
    wj=[];P0=arb_poly([])
    for i,t in enumerate(JJ):
        L=nodes(JJ[:i]+JJ[i+1:]);wit=(arb_poly([0,1,-1])*L).integral()(O)/nz(L(t));wj.append(wit)
        if i in (0,2,4):
            others=[JJ[h] for h in (0,2,4) if h!=i]
            P0=P0+nodes(others)*(wit*(t-z)*(t-y)*S(t)*N6(t))
    for i in range(10):ck(dot(wj,[t**i for t in JJ])-O/((i+2)*(i+3)))
    # Each component is an affine interpolant; the primitive coordinates here are physical, not symbolic marks.
    f=[];fa=scale(mu[0],-1/nz(K2(a)*Dr(a)));fb=scale(mu[1],-1/nz(K2(b)*Dr(b)))
    for u,v in zip(fa,fb):
        f.append((arb_poly([-b,1])*u-arb_poly([-a,1])*v)*(1/nz(a-b)))
    fz=[p(z) for p in f];k=div(mu[2][0],fz[0]);ck(mu[2][1]-k*fz[1])
    I=W*K.derivative()(z)*N(z)
    w=div((z-1)*(Dr(z)+k/K2(z)),P0(z)+k*I/K2(z));Dz=nz(z-1-w*I)
    kappaJ=(arb_poly([0,1,-1])*nodes([JJ[j] for j in (0,2,3,4)])).integral()(O)
    nz(kappaJ)
    U=[];p=arb_poly([-1,1]);qall=[];ell=[]
    for j in (0,1,2):
        i=(2,3,1)[j]
        l=nodes(osites[:i]+osites[i+1:]);ell.append(l*(1/nz(l(bad[j]))))
    for j in (0,1):
        Q=(p*Dr)*f[j];P=P0*f[j];qall.append(Q)
        for i,s in enumerate([a,b]):
            oi=(2,3)[i]
            ck(P(s)+o[oi]*mu[i][j]*S.derivative()(s)*N8(s))
        # The derivative residue is nonzero on a suitable linear combination of the two columns.
        Lz=(nodes([Z,y,a,b])*Q).integral()(O)
        ck(Lz+S(z)*fz[j]*kappaJ)
        ck((z-1)*P(z)-Q(z)*I+N(z)*Lz)
        ck(Q(z)-w*P(z)+mu[2][j]*Dz/K2(z))
        u=[P(t)/nz(S(t)*N8.derivative()(t)*l) for t,l in zip(c,la)]
        u[2]+=o[1]*mu[2][j]/la[2]
        U.append(u)
        for h in range(6):
            ck(dot(la,[t**h*v for t,v in zip(c,u)])-sum(m[j]*v*s**h for s,m,v in zip(bad,mu,[o[2],o[3],o[1]])))
    d=[(t-1)/nz(K(t)*N.derivative()(t)) for t in off];d=d[:2]+[w*la[2]]+d[2:]
    k0=div(-la[-2]*(1-c[-2])**2/2,d[-2]);d=scale(d,k0)
    for h in range(5):ck(dot(d,[K(t)*t**h for t in c]))
    def mark(j,h):return [u*t**h+sum(m[j]*s**h*l(t) for s,m,l in zip(bad,mu,ell)) for u,t in zip(U[j],c)]
    for j in (0,1):
        for h in range(4):ck(dot(d,mark(j,h)))
    # First two reverse rows of a genuine strict chronological B. Further highest order-ten conditions are linear in B.
    r0=[l*(1-t) for l,t in zip(la,c)];r1=[l*(1-t)**2/2+h for l,t,h in zip(la,c,d)]
    ck(r0[-1]);ck(r1[-1]);ck(r1[-2]);pairs=[(i,j) for j in range(7) for i in range(j+1,8)]
    M=[];bbb=[]
    for j0 in range(7):
        M.append([la[i]*int(j==j0) for i,j in pairs]);bbb.append(r0[j0])
        if j0<6:
            M.append([la[i]*(1-c[i])*int(j==j0) for i,j in pairs]);bbb.append(r1[j0])
    # Work in the affine modal coordinates f=1 and f=X-z. For the latter, h=-X*J5
    # differs from the marked cardinal lift by K times an affine polynomial.
    FM=nz(f[0][0]*f[1][1]-f[1][0]*f[0][1])
    coeff=[f[1][1]/FM,-f[0][1]/FM]
    bot=[(-z*f[1][1]-f[1][0])/FM,(f[0][0]+z*f[0][1])/FM]
    Hstar=arb_poly([0,-1])*J
    for s,m in zip(bad,mu):ck(Hstar(s)-dot(bot,m))
    for i,t in enumerate(c[:-1]):ck(Hstar(t)+dot(bot,[U[0][i],U[1][i]]))
    nz(Hstar(c[-1])+dot(bot,[U[0][-1],U[1][-1]]))
    ck((T**3*Hstar).integral()(O))
    top=[K,K*arb_poly([0,1]),sum((l*dot(coeff,m) for l,m in zip(ell,mu)),arb_poly([]))]
    zz=[[h(t)+(dot(coeff,[U[0][i],U[1][i]]) if j==2 else 0) for i,t in enumerate(c)] for j,h in enumerate(top)]
    for rr,g in (([l*(1-t)**2 for l,t in zip(la,c)],3),(r1,6)):
        for h,v in zip(top,zz):
            M.append([rr[i]*v[j] for i,j in pairs]);bbb.append((T**3*h).integral()(O)/g)
    sol,rnk,mng=solve(M,bbb);assert rnk==len(M)==19 and mng>q("1e-12")
    B=[[Z]*8 for _ in range(8)]
    for (i,j),v in zip(pairs,sol):B[i][j]=v
    for j in range(8):
        ck(sum(la[i]*B[i][j] for i in range(8))-r0[j])
        ck(sum(r0[i]*B[i][j] for i in range(8))-r1[j])
    for i,t in enumerate(c):
        E=[integ(col,t)-sum(B[i][j]*pv(col,c[j]) for j in range(i)) for col in zip(*D)]
        r=sumv(E,sumv(scale(qa,U[0][i]),scale(qb,U[1][i])))+B[i][:i]
        ck(sum(r)-t);A.append(r)
    assert [len(r) for r in A]==list(range(19))
    assert all(any(0 not in u-v for u,v in zip(A[i],A[j]+[Z]*(i-j))) for i in range(19) for j in range(i))
    if emit:
        print('retained physical clock',z.str(13),'seven off-site clocks, two separate nonzero old/raw masses',o[1].str(13),la[2].str(13))
        print('Gaussian cardinal residue',kappaJ.str(15),'contact difference (before chronology scaling)',Dz.str(14))
        print('12 scalar moments; each actual mode passes six pure moments and four cost-two marked tests; five cost-two safe moments')
        print('all eight strict raw stages realized; 19 independent literal chronology/source equations; every pivot > 1e-12')
        print('the remaining source -X J5 is terminal only and its canonical third-primitive target vanishes')
    return A,Bscalar+la
def final():
    A,b=attach(True)
    @lru_cache(None)
    def grade(t):return 1+sum(grade(s) for s in t)
    @lru_cache(None)
    def gamma(t):return grade(t)*prod(map(gamma,t))
    @lru_cache(None)
    def phi(t):
        cs=[phi(u) for u in t]
        return [prod((dot(r,u[:len(r)]) for u in cs),start=O) for r in A]
    trees=[(1,())]
    def grow(n,j):
        if n==0:yield ()
        for i in range(j,len(trees)):
            h,t=trees[i]
            if h>n:break
            for u in grow(n-h,i):yield (t,)+u
    for n in range(2,12):trees.extend((n,u) for u in list(grow(n-1,0)))
    low=bad=0;first=None
    for n,u in trees:
        val=dot(b,phi(u))-O/gamma(u)
        if n<=10:ck(val);low+=1
        elif 0 not in val:
            bad+=1
            if first is None:first=val
    assert low==1205 and bad>0
    print('original, unscaled rooted conditions through order ten',low,'separated order-eleven failures',bad,'first',first.str(13))
if __name__=='__main__':final()
