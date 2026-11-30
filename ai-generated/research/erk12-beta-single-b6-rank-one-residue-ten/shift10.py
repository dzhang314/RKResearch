"""Exact five-control rank-one residue p10/b11 continuation with rational stage inputs."""
from rankone import *
from mode import rect
from gate import T,interp,sol
from math import prod
from collections import namedtuple
from time import perf_counter
T0=perf_counter()
def m(*st):print(round(perf_counter()-T0,2),*st,flush=True)
FIX=[x,y,z,*map(Q,['2122409/25000000','9/50','57/100','81/100','97/100'])]
Base=namedtuple('Base','A c p b az pz bz X EA EAz b20 S Sz V J Q0 N rawP h eps L0')
Final=namedtuple('Final','base extra L P')
@lru_cache(None)
def tp(j):
    C=alg.MOD
    if not j:return Q(3)
    return -sum(Q(str(C[3-k]))*tp(j-k)for k in range(1,j))-j*Q(str(C[3-j]))
def tr(u):
    u=F(u)
    return sum(tp(j)*Q(str(u.a[j]))for j in range(3))
def phase(J):
    a,b,t=FIX[-3:];rt=-T(0,t);rb=2*rt
    L=interp(t,b,-T(1,t)/rt,(t*(T(0,b)+rb)-T(1,b))/rb)
    P0=interp(t,b,Q(0),rt*(T(0,b)+rb)/rb)
    n=rt*T(0,a)+(rb-rt)*(t*T(0,a)-T(1,a))/(t-b)
    d=rt+(rb-rt)*(t-pol(L,a))/(t-b)-pol(P0,a)
    ra=-n/d; assert ra and rb and rt
    Q0=P(s.interpolate([(q,J.eval(q)/(r*(1-q)))for q,r in zip([a,b,t],[ra,rb,rt],strict=True)],X))
    assert Q0.degree()==2 and Q0.gcd(J).degree()==0 and Q0.gcd(P(X*(X-E)*(1-X))).degree()==0
    assert all(Q0.eval(q)for q in FIX)
    return Q0,L,P0
def source():
    J,W=gauss()
    A,d,F0,h=ingress(J)
    Q0,Lp,Pp=phase(J)
    B8=nod(FIX)
    R3=(-F0*Q0*P(1-X)*s.invert(B8*W,J)).rem(J)
    assert R3.degree()==3
    eps=1/R3.LC()
    V=eps*R3;N=B8*V
    assert V.LC()==1 and (N*W+eps*F0*Q0*P(1-X)).rem(J).is_zero
    assert V.gcd(V.diff()).degree()==0 and V.gcd(J*B8*F0*Q0*P(X*(X-E)*(1-X))).degree()==0
    alg.MOD=FP([FQ(str(v))for v in co(V)]);tp.cache_clear()
    a=F(FP([0,1]))
    bfun=lambda t:pe(F0*Q0,t)*eps/(t*(t-E)*pe(J*N.diff(),t))
    bZ=bfun(a);bb=[bfun(q)for q in FIX]
    assert all(bb)and bZ/bZ==1
    G=s.Matrix(3,3,lambda i,j:[Q(0),E,Q(1)][j]**i)
    b0,be,bt=G.inv()*s.Matrix([Q(1,i+1)-sum(b*q**i for b,q in zip(bb,FIX,strict=True))-tr(bZ*a**i)for i in range(3)])
    assert b0 and be and bt
    powers,g1,g0=wdec(A,d,F0,h)
    for k in FIX[3:]:A.append(pad(list(map(C,row(k,powers,g1,g0,F0,h))),len(A)))
    v=[list(map(lambda t:F(str(t)),f))for f in powers]
    g=[list(map(lambda t:F(str(t)),f))for f in (g1,g0)]
    az=row(a,v,*g,F0,h)
    b=[b0]+[Q(0)]*6+[be]+bb
    A=[[Q(str(v))for v in r]for r in A];c=list(map(sum,A))
    p=[b0*(1-x)for b0,x in zip(b,c,strict=True)];pZ=bZ*(1-a)
    assert len(A)==16 and c[8:]==FIX
    assert sum(az)==a
    e=[(p[j]-sum(b[i]*A[i][j]for i in range(j+1,16))-(tr(bZ*az[j])if j<11 else 0))/bt for j in range(16)]
    ez=pZ/bt
    assert sum(e)+tr(ez)==1
    U=P(X*(X-E))*N
    sfun=lambda t:pe(F0,t)*eps/pe(U.diff(),t)
    sw=[sfun(0)]+[Q(0)]*6+[sfun(E)]+[sfun(q)for q in FIX]
    sZ=sfun(a)
    assert sw[-1]==-p[-1]*T(0,c[-1]) and all(sw[i]for i in [0,7,*range(8,16)])
    assert sZ/sZ==1
    for k in range(12):
        assert sum(q*v**k for q,v in zip(b,c,strict=True))+tr(bZ*a**k)+bt==Q(1,k+1)
        if k<11:assert sum(q*v**k for q,v in zip(p,c,strict=True))+tr(pZ*a**k)==Q(1,(k+1)*(k+2))
        if k>=6:continue
        for poly in (h,h*s.invert(F0,U).rem(U)):
            H0=[Q(0)]*8+[poly.eval(q)for q in FIX]
            Hz=pe(poly,a)
            z0=[u*v**k for u,v in zip(H0,c,strict=True)]
            assert not(eq(b,z0)+tr(bZ*Hz*a**k))
            if k<=4:assert not(eq(p,z0)+tr(pZ*Hz*a**k))
            if k<=3:assert not(eq(sw,z0)+tr(sZ*Hz*a**k))
    rf=lambda pp:(pp*h*s.invert(F0,U)).rem(U).nth(12)
    d0=P(rf(P(1))*X-rf(P(X)))
    assert d0 and d0.degree()<2 and not rf(d0) and rf(P(X)*d0)
    m('Literal scalar, first-seven flat grade and genuine V7/V8 carrier split. ε',float(eps))
    return Base(A,c,p,b,az,pZ,bZ,a,e,ez,bt,sw,sZ,V,J,Q0,N,F0,h,eps,d0),Lp,Pp

def profiles(B,ex,T):
    A,c,p,b,az,pZ,bZ,a,e,ez,bt,*_=B
    D={};Pr={}
    for r in T:
        n=size(r)
        f=[prod(Pr[u][0][i]for u in r)for i in range(16)]
        g=prod((Pr[u][1]for u in r),start=F(1))
        t=prod((Pr[u][2]for u in r),start=Q(1))
        D[r]=(f,g,t)
        Pr[r]=([n*(sum(v*f[j]for j,v in enumerate(x))+(tr(ex[i-11]*g)if i>=11 else 0))
                for i,x in enumerate(A)],n*sum(v*u for v,u in zip(az,f[:11],strict=True)),
                n*(eq(e,f)+tr(ez*g)))
    return D,Pr

def cont():
    B,L,P0=source()
    A,c,p,b,AZ,pz,bz,X,EA,EAz,bt,S,Sz,V,J,Q0,N,F0,h,eps,L0=B
    Ds=catalog(7);lo=[a for a in Ds if size(a)<=6]
    D,_=profiles(B,[F(0)]*5,Ds)
    W=[p,[p*u for p,u in zip(p,c,strict=True)],S,
       [p*u*u for p,u in zip(p,c,strict=True)],[v*u for v,u in zip(S,c,strict=True)]]
    Wz=[pz,pz*X,Sz,pz*X**2,Sz*X]
    Out=[[u*T(0,x)+v for u,x,v in zip(p,c,S,strict=True)],
         [u*T(1,x)+v*pol(L,x)for u,x,v in zip(p,c,S,strict=True)],
         [v*pol(P0,x)for v,x in zip(S,c,strict=True)],
         [u*T(2,x)for u,x in zip(p,c,strict=True)],[Q(0)]*16]
    Oz=[pz*T(0,X)+Sz,pz*T(1,X)+Sz*pol(L,X),Sz*pol(P0,X),pz*T(2,X),F(0)]
    T1=[list(a)for a in A];ex=[F(0)]*5
    for j in range(16):
        ix=list(range(max(j+1,13),16))
        rhs=[o[j]-sum(w[i]*T1[i][j]for i in range(j+1,16))-(tr(wz*AZ[j])if j<11 else 0)
             for o,w,wz in zip(Out[:3],W[:3],Wz[:3],strict=True)]
        if ix:
            ans=sol([[w[i]for i in ix]for w in W[:len(ix)]],rhs[:len(ix)])
            assert all(eq([w[i]for i in ix],ans)==u for w,u in zip(W[:3],rhs,strict=True))
            for i,u in zip(ix,ans,strict=True):T1[i][j]+=u
        else:assert not any(rhs)
    inv=[sol([w[-3:]for w in W[:3]],[Q(j==k)for j in range(3)])for k in range(3)]
    ex[-3:]=[sum(u*v for u,v in zip(Oz[:3],d,strict=True))for d in zip(*inv,strict=True)]
    def adj(w,wz):
        return ([sum(w[i]*T1[i][j]for i in range(j+1,16))+(tr(wz*AZ[j])if j<11 else 0)for j in range(16)],
                sum(u*v for u,v in zip(ex,w[11:],strict=True)))
    for w,wz,o,oz in zip(W[:3],Wz[:3],Out[:3],Oz[:3],strict=True):assert adj(w,wz)==(o,oz)
    M=[f[:11]+[tr(g*X**k)for k in range(3)]for f,g,_ in D.values()]
    def res(i):
        r,rz=adj(W[i],Wz[i])
        rf=[a-b for a,b in zip(Out[i],r,strict=True)];g=Oz[i]-rz
        return [eq(rf,u)+tr(g*v)for u,v,_ in D.values()]
    u,v=[rect(M,res(k),14,Q,True)for k in (3,4)]
    M0=[w[11:]for w in W]
    ru=sol(M0,[Q(0)]*3+[Q(1),Q(0)]);rv=sol(M0,[Q(0)]*3+[Q(0),Q(1)])
    for i in range(5):
        for j in range(11):T1[i+11][j]+=ru[i]*u[j]+rv[i]*v[j]
        ex[i]+=F(u[11:])*ru[i]+F(v[11:])*rv[i]
    for w,wz,o,oz in zip(W[:3],Wz[:3],Out[:3],Oz[:3],strict=True):assert adj(w,wz)==(o,oz)
    assert not any(res(3))and not any(res(4))
    d=[[t-u for t,u in zip(tr,ar,strict=True)]for tr,ar in zip(T1,A,strict=True)]
    assert all(not(eq(d[i],f[:i])+tr(ex[i-11]*g))for i in range(11,16)for f,g,_ in [D[r]for r in lo])
    bc,bcz=adj(b,bz);EA=[(u-v)/bt for u,v in zip(p,bc,strict=True)];EAz=(pz-bcz)/bt
    m('Five actual receiver rows and rank14 grade-seven donors: 3 full, 2 true graded adjoints.')
    return Final(B._replace(A=T1,EA=EA,EAz=EAz),ex,L,P0)
def check(w):
    B,ex,L,P0=w
    A,c,p,b,az,pz,bz,X,EA,EAz,bt,S,Sz,*_=B
    D,Pr=profiles(B,ex,catalog(12))
    counts=[0]*6
    for r,(f,g,t) in D.items():
        n=size(r)
        if n<=9:assert not(eq(S,f)+tr(Sz*g));counts[2]+=1
        if n<=8:assert not(eq(S,[u*v for u,v in zip(f,c,strict=True)])+tr(Sz*X*g));counts[3]+=1
        if n<=10:assert eq(p,f)+tr(pz*g)==Q(1,n*(n+1));counts[0]+=1
        if n<=11:assert eq(b,f)+tr(bz*g)+bt*t==Q(1,n);counts[1]+=1
        if all(size(u)<=6 for u in r):
            if n<=11:assert eq(p,f)+tr(pz*g)==Q(1,n*(n+1));counts[4]+=1
            assert eq(b,f)+tr(bz*g)+bt*t==Q(1,n);counts[5]+=1
        if n<=6:assert Pr[r][2]==1
    r=tuple(sorted(((((),)*6),(),(),())))
    f,g,t=D[r];delta=eq(p,f)+tr(pz*g)-Q(1,132)
    f,g,t=D[(r,)];assert delta and eq(b,f)+tr(bz*g)+bt*t-Q(1,12)==11*delta
    m('Exact physical counts p10,b11,S9,SC8,p-flat11,b-flat12;',counts,'explicit p11 failure:',float(delta))
    return delta
def real(B):
    V,J=B.V,B.J
    cv=lambda P:list(map(QF,map(str,co(P))))
    ranges=[('26/100','27/100'),('73/100','74/100'),('91/100','92/100')]
    rc=[bracket(cv(J),QF(l),QF(u),150)for l,u in [('8/100','9/100'),*ranges]]
    rv=[bracket(cv(V),QF(l),QF(u),145)for l,u in ranges]
    pts=[I(QF(str(t)))for t in [0,E,1,*FIX]]+rc+rv
    assert all((u-v).sign()for i,u in enumerate(pts)for v in pts[i+1:])
    assert all(pol(cv(P),t).sign()for P in (B.Q0,B.rawP,J,B.N.diff())for t in rv)
    m('Three disjoint real variable clocks:',*[u.show()for u in rv],'; nonzero b20',float(B.b20))
    return rv
if __name__=='__main__':
    v=cont();real(v.base);check(v)
