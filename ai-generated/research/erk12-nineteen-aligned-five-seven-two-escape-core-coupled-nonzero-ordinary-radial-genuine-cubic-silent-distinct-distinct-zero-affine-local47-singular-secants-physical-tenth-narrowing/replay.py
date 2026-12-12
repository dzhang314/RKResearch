from pathlib import Path
from hashlib import sha256
from json import loads
from itertools import combinations
from sympy import GF
from sympy.polys.rings import ring
base=Path(__file__).resolve().parent.parent
pins=loads("[[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-secants-physical-head-narrowing\",\"f30f3a6542293cc32ce02af8ea702a598ebe4aa8fcbb8c86920314fd8fda6eb9\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection\",\"119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales\",\"7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9\"]]")
for d,h in pins:
    assert sha256((base/d/'SHA256SUMS').read_bytes()).hexdigest()==h,d
sym=base/"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection"/'replay.py'
assert sha256(sym.read_bytes()).hexdigest()=='6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
Z={}
exec(compile(sym.read_text().split('\nclass Chart:',1)[0],str(sym),'exec'),Z)
dot,solve,det=Z['dot'],Z['solve'],Z['det']
K=GF(47)

def f(x):return x*x*(2-x)
def wh(x):return x*x*(x-1)*(3*x-7)/3
def W0(x,v):return (-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*v)/12
def D5(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
def bb(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def gg(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]

def setup(L,rr,hs,vy,ddh,ddy):
    R,x=ring('x',L);one=L.one; zero=L.zero;t=L(33);rr,hs,vy,ddh,ddy=map(L,(rr,hs,vy,ddh,ddy))
    zeroR=R.zero
    XM2=x-2
    def quo(a,b):
        q,r=a.div(b);assert r==0,(a,b,r);return q
    def fun_old(fun):
        p0=fun(one,one,zero);pb=fun(L(2),L(-4),zero);pv=fun(L(2),zero,L(-4)/3)
        hp=fun(x,f(x),wh(x))
        if isinstance(hp,list):
            diff=[quo(a-R(b)-(x-1)*(c-b),(x-1)*(x-2))for a,b,c in zip(hp,p0,pv)]
            return [p0,pb,pv,[g(L(2))for g in diff],[g(hs)for g in diff]]
        diff=quo(hp-R(p0)-(x-1)*(pv-p0),(x-1)*(x-2))
        return [p0,pb,pv,diff(L(2)),diff(hs)]
    M=fun_old(lambda x,v,w:bb(x,v))
    de=det(M,one); assert de!=zero
    def fit0(fun):
        res=solve(M,fun_old(fun),one)
        assert res is not None
        return res
    Tt=(lambda x,v,w:x**5,lambda x,v,w:x*x*v,lambda x,v,w:w)
    drv=fit0(lambda x,v,w:(x-1)*v)
    A,B=D5(2*t),D5(t)
    kap=L(26)
    D=-3*x+(16*B-5*A)/A+12*kap*(x-1)
    P=-4*D5(t*x)/(3*A)
    mm=one/3+(x-2)*(A+4*B)/(3*A)+(x-1)*(x-2)*kap
    N=quo(12*P+x**3*(3*x*x-15*x+20),x-2)
    Q=(x-2)*(x-hs)
    T=(x-2)*(x-rr)
    print('normalized unit old harmonic determinant',de,flush=True)
    assert D(L(2))==zero and P(L(2))==L(-4)/3
    assert P(rr)-mm(rr)*f(rr)==wh(rr)
    Vfar=f(rr)
    dnear=5*ddy*vy/4
    dfar=5*rr*(rr-1)*Q(rr)/4
    assert dnear!=zero and dfar!=zero
    print('scaled actual old rebates',dnear,dfar,flush=True)
    oldx=(one,L(2),hs,rr)
    Vinv=[[a**j for j in range(4)]for a in oldx]
    assert det(Vinv,one)!=zero
    raw=[]
    dn=[]
    for i,tt in enumerate(Tt):
        fi=fit0(tt)
        li=(L(-1),L(3),zero)[i]
        ss=lambda X:X**6/6 if i==0 else X*0
        vr=lambda X,V,W:dot(fi,gg(X,V))-ss(X)-li*W
        vs=vr(x,f(x),wh(x))
        assert vs(L(2))==zero
        p0=vr(one,one,zero);p1=vr(L(2),L(-4),zero)/L(-4)
        nh=-quo(vs,x-2)(L(2))/4
        ell=3*(nh-p1)
        Gh=-wh(hs)/(hs*hs)
        jh=vs(hs)/f(hs)-ell*Gh
        jl=(vr(rr,Vfar,wh(rr))-ell*(rr-2)*wh(rr))/Vfar
        ji=solve(Vinv,[p0,p1,jh,jl],one)
        assert ji is not None
        J=R.from_dict({(j,):c for j,c in enumerate(ji)})
        def lhs(V):
            W=W0(x,V)
            return vr(x,V,W)-(x-2)*W*ell-J*V+(x-2)**2*(D*V-N)*ell/12
        h=quo(lhs(one)-lhs(zero),x-2)
        c=quo(lhs(zero),x-2)
        def donor(X,V,W):
            return tt(X,V,W)-dot(fi,bb(X,V))-li*((X-1)*V-dot(drv,bb(X,V)))
        v=donor(L(2),vy,-(vy+4)/3)
        w=donor(rr,Vfar,wh(rr))
        assert v==zero
        nv=quo(donor(x,vy,W0(x,vy)),x-2)(L(2))*ddy
        dn.append(nv)
        raw.append([h,R(v),R(w),c])
    mark=[D,zeroR,zeroR,-N]
    diff=[zeroR,(2-x)*dnear,(rr-x)*dfar,zeroR]
    rows=[raw[0],raw[1],mark,diff]
    cut=(x-1)*Q*T
    B10=quo(det(rows,R.one),cut)
    return R,x,D,N,P,mm,B10,rows,quo,(dnear,dfar,dn)


cases=[
 (8,39,15,44,42,41,29,39,4,28,[43,9,22,25],22,-6,30,43,45),
 (8,39,37,44,42,11,29,39,4,7,[9,15,21,26],1,-10,27,21,43),
 (39,8,2,5,3,2,39,17,43,41,[12,20,16,19],13,18,7,43,32),
 (39,8,37,5,3,3,39,17,43,19,[33,8,44,17],29,-21,12,44,14),
]
for r,hh,v,dh,dy,zs,sig,dt,dr,det0,us,lead0,sq0,lead2,head2,tap2 in cases:
    print('auxiliary rho branch and near old physical head',r,zs,v,flush=True)
    R,x,D,N,P,mm,B,rows,quo,ddata=setup(K,r,hh,v,dh,dy)
    assert B==lead0*x*(x-2)
    dn,df,dycoef=ddata
    # Genuine old squares: solve in (sigma R0*, sigma R1*, k, sigma u).
    yf=K(2);wy=K(-v-4)/3;wh2=K(-4)/3
    Hrow=[K.zero,K.zero,K(4),K(dh)*wh2]
    Trow=[K(dy*v),K(2*dy*v),K(-3)*wy,K(dy)*wy]
    def far(X):
       b=f(X)*(X-1)*(X-2)
       return [b,b*X,K.zero,(X-2)*wh(X)]
    M0=[Hrow,Trow,far(K(8)),far(K(39))]
    rhs=[K.zero,K(v*(v+4)),K.zero,K.zero]
    assert det(M0,K.one)==K(det0)
    vals=solve(M0,rhs,K.one)
    assert vals==[K(j)for j in us]
    a0,a1,k,u=vals
    print('unit four old-square determinant, scaled physical square coefficients',det0,vals,flush=True)
    # True stage ten residue 0, with unchanged unweighted tap columns.
    row0=[[q(K.zero)for q in row[:-1]]for row in rows]
    rhs0=[-row[-1](K.zero)for row in rows]
    idx=(0,2,3)
    D0=det([row0[i]for i in idx],K.one)
    assert D0!=K.zero
    v0,a,b=solve([row0[i]for i in idx],[rhs0[i]for i in idx],K.one)
    assert v0==K(23) and all(dot(a0,[v0,a,b])==b0 for a0,b0 in zip(row0,rhs0))
    w0=P(K.zero)-mm(K.zero)*v0
    residual0=-2*(-v0*a0+u*w0)
    assert residual0==K(sq0)!=K.zero
    print('unit true B10 leader; origin coefficient determinant and scaled square rejection',lead0,D0,residual0,flush=True)
    # At true residue 2, powers of the actual scale (not next digits).
    sig,Dt,Dr,zs=[K(q)for q in (sig,dt,dr,zs)]
    Dbase=(Dt+zs*Dr)/sig
    Nbase=-K((31 if r==8 else 16)*42)*K(2-r)/K(r)
    rs=[]
    for j in (0,1):
        b,ey,ez,a=rows[j]
        assert b(K(2))==K.zero and a(K(2))==K.zero
        bd=b.diff(x)(K(2)); ad=a.diff(x)(K(2))
        cz=(dy-dh)*ad
        sb=(x-dy)*bd-cz/K(v)
        sa=(x-dh)*ad
        sx=R(dycoef[j])+(x-dy)*(ez(K.zero)*dn/(K(r-2)*df))
        rs.append([sb,sx,sa])
    rs.append([x*D.diff(x)(K(2))+Dbase,R(12*dn),-x*N.diff(x)(K(2))-Nbase])
    H=det(rs,R.one)
    assert H.degree()==3 and H[3,]==K(lead2)!=K.zero
    J=quo(H,(x-dh)*(x-dy))
    assert J==lead2*x
    # The only integral mu residue is 0. This is not true equality X10=2.
    rr=[[p(K.zero)for p in row[:-1]]for row in rs]
    ss=[-row[-1](K.zero)for row in rs]
    idx=(0,2)
    dh0=det([rr[j]for j in idx],K.one)
    assert dh0!=K.zero
    h10=solve([rr[j]for j in idx],[ss[j]for j in idx],K.one)
    assert h10==[K(head2),K(tap2)] and all(dot(a,h10)==b for a,b in zip(rr,ss))
    V=h10[0];W=-(V+4)/3
    assert V*V+4*V+3*k*W==K.zero
    print('near 2 projective leading determinant and true affine quotient',lead2,J,flush=True)
    print('normal residual mu=0: unit head/tap solve, true square still passes',dh0,h10,W,flush=True)
print('all four residue-0 states excluded; residue-2 states narrowed, neither secant disc excluded')
