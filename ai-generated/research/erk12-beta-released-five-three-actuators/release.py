"""Exact grade-five release before an honest Radau receiver and the late B6 row."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-single-b6-rank-one-residue-ten'))
from rankone import *
from mode import shape,rect
from math import prod
from time import perf_counter
T0=perf_counter()
def log(*v):print(round(perf_counter()-T0,2),*v,flush=True)
e=Q(1,2);zeta=Q(13,25)
C9=list(map(Q,['1/10','1/3','2/5','11/25','3/5','2/3','4/5','17/20','19/20']))
J=gauss()[0]
D=P(X*(X-e))*J
Ua=P((36*X**2-59*e*X+21*e**2)/180)
Va=P(X*(3*X-2*e)/90)
U=Ua*P(X**2*(X-e));V=Va*P(X**2*(X-e))
DU=U.diff().exquo(P(X));DV=V.diff().exquo(P(X))
def orient():
    Y=s.Symbol('Y')
    g=DU.as_expr()*Va.as_expr().subs(X,Y)-DV.as_expr()*Ua.as_expr().subs(X,Y)
    m=P(s.resultant(J.as_expr().subs(X,Y),g,Y)).monic()
    assert m.degree()==12 and m.is_irreducible
    alg.MOD=FP([FQ(str(v))for v in co(m)])
    x=F(FP([0,1]))
    g0=[pe(DU,x)*Va.nth(k)-pe(DV,x)*Ua.nth(k)for k in range(3)]
    u=alg.pgcd(list(map(lambda v:F(str(v)),co(J))),g0)
    assert len(u)==2 and u[-1]==1
    y=-u[0]
    assert not pe(J,y)and not (pe(DU,x)*pe(Va,y)-pe(DV,x)*pe(Ua,y))
    # Outward signs pin the two real branches and all exact divisors.
    cv=lambda p:list(map(QF,map(str,co(p))))
    a,b=QF(147,1000),QF(148,1000)
    assert m.count_roots(Q(str(a)),Q(str(b)))==1
    xr=bracket(cv(m),a,b,170)
    qf=lambda v:[QF(str(v.a[i]))for i in range(12)]
    yr=pol(qf(y),xr)
    assert QF(265,1000)<yr.lo<=yr.hi<QF(266,1000)
    assert pol(cv(J.diff()),I(QF(265,1000),QF(266,1000))).sign()
    points=[I(QF(str(v)))for v in [0,e,1,zeta,*C9]]+[xr,yr]
    assert all((p-q).sign()for i,p in enumerate(points)for q in points[i+1:])
    for u0 in [pe(U.diff(),x),pe(U,y),pe(D,x),pe(U.diff(),y)*pe(V,y)-pe(V.diff(),y)*pe(U,y)]:
        assert u0 and pol(qf(u0),xr).sign()
    log('Exact degree-12 field, oriented x / matched Radau y:',xr.show(),yr.show())
    return x,y,xr,m

def rank(M):
    t=[list(r)for r in M];r=0
    for j in range(len(M[0])):
        k=next((i for i in range(r,len(t))if t[i][j]),None)
        if k is None:continue
        t[r],t[k]=t[k],t[r];d=t[r][j]
        t[r]=[a/d for a in t[r]]
        for k in range(r+1,len(t)):
            d=t[k][j]
            if d:t[k]=[u-d*v for u,v in zip(t[k],t[r],strict=True)]
        r+=1
        if r==len(t):break
    return r

def exact():
    x,y,xr,p=orient()
    A=[[F(str(e*Q(q)))for q in r.split()]for r in rows]
    B=[F(str(e*Q(q)))for q in weights.split()]
    G=shape(A,T6)
    assert all(eq(B,G[t])==F(str(e))**size(t)/size(t)for t in T6)
    # Check the exact old through-five nominal alias plane over Q;
    # these are genuine linear combinations of actual input profiles.
    o=[[Q(str(F(u).a[0]))for u in G[t]]for t in T5]
    S=s.Matrix(o).T.nullspace()
    data=[P(sum(u*X**(size(t)-1)for u,t in zip(w,T5,strict=True)))for w in S]
    mat=lambda fs:s.Matrix([[p.nth(j)for j in range(5)]for p in fs])
    M=mat(data); M2=mat([U.diff(),V.diff()])
    assert M.rank()==M2.rank()==M.col_join(M2).rank()==2
    assert rank([G[t]for t in T4])==6 and rank([G[t]for t in T5])==7
    A.append(rect([G[t]for t in T4],[x**size(t)/size(t)for t in T4],6,F,True))
    q5=shape(A,T5); assert rank(list(q5.values()))==8
    H0=lambda r:pe(D,r)/(r-zeta)
    assert H0(x) and not H0(y)and not H0(F(str(e)))
    eta={t:(eq(A[-1],G[t])-x**size(t)/size(t))/H0(x)for t in T5}
    w=next(t for t,a in eta.items()if a)
    assert all(size(k)==5 for k in eta if eta[k])
    A.append(rect(list(q5.values()),[y**size(t)/size(t)for t in T5],8,F,True))
    assert A[-1][7]==pe(U,y)/pe(U.diff(),x) and A[-1][7]
    qF=lambda v:[QF(str(v.a[i]))for i in range(12)]
    assert pol(qF(A[-1][7]),xr).sign()
    q5=shape(A,T5); M=list(q5.values()); assert rank(M)==9
    R=[rect(M,[F(Q(1,k)if size(t)==k else 0)for t in T5],9,F,True)for k in range(1,6)]
    HH=rect(M,list(eta.values()),9,F,True)
    def wrow(c):
        return [sum(v*c**(k+1)for k,v in enumerate(a[:5]))+a[5]*H0(c)for a in zip(*R,HH,strict=True)]
    assert wrow(x)==A[7]+[F(0)]*2 and wrow(y)==A[8]+[F(0)]
    assert wrow(F(str(e)))==B+[F(0)]*2 and not any(wrow(F(0)))
    # Select the third extra donor by the exact rank-loss equation
    # on the OLD rough residual right annihilator.
    cOld=[sum(a,F(0))for a in A[:7]]
    DD=s.Matrix([[Q(str((F(G[t][i])-cOld[i]**(size(t)-1)).a[0]))for i in range(1,7)]for t in T6])
    k0=DD.nullspace();assert len(k0)==1
    om=[F(str(u))for u in k0[0]]
    kk=[F(0),x,y,F(str(C9[0])),F(str(C9[1]))]
    fp=F(str(zeta))
    N5=lambda q:prod(q-v for v in kk)
    r=lambda a:sum(w*(pe(D,fp)*N5(c)*(c-a)-N5(fp)*(fp-a)*pe(D,c))/(c-fp)
                    for w,c in zip(om,cOld[1:],strict=True))
    p0,p1=r(F(0)),r(F(1))-r(F(0)); assert p1 and pol(qF(p1),xr).sign()
    d2=-p0/p1;assert not r(d2)
    td=pol(qF(d2),xr)
    assert QF(512,1000)<td.lo<=td.hi<QF(513,1000)
    c9=list(map(lambda u:F(str(u)),C9))
    c9[2]=d2
    assert all(d2!=u for u in [F(0),F(str(e)),fp,x,y]+c9[:2]+c9[3:])
    for u in c9:A.append(wrow(u)+[F(0)]*(len(A)-9))
    c=[sum(a,F(0))for a in A]; assert c[7:]==[x,y]+c9
    log('Third donor chosen by exact scalar linear rank-loss equation:',td.show())
    V6=shape(A[:13],T6);rk6=rank(list(V6.values()))
    assert rk6==12
    D6=[[G[t][i]-c[i]**(size(t)-1)for i in range(1,7)]for t in T6]
    assert rank(D6)==5 and rank(D6+[[a*c[i+1]for i,a in enumerate(t)]for t in D6])==6
    # Two independent actual V5-null sources at the next two physical
    # ordinary donors. Both polynomial receiver profiles are strictly
    # chronological, and their factor X-e preserves the late honest B6.
    G5=shape(A,T5)
    G6=shape(A,T6)
    taps=[]
    changes=[]
    for j in (9,10):
        q0=rect(M,[-G5[t][j]for t in T5],9,F,True)
        w0=q0+[F(0)]*(j-9)+[F(1)]
        assert all(not eq(w0,G5[t][:j+1])for t in T5)
        taps.append(w0)
        changes.append([eq(w0,G6[t][:j+1])for t in T6])
        for i in range(j+1,18):
            rho=prod(c[i]-a for a in [F(0),F(str(e)),*c[7:j+1]])
            A[i]=[u+(rho*w0[k]if k<=j else F(0))for k,u in enumerate(A[i])]
        assert A[11][j]
    assert rank(changes)==2 and [sum(r,F(0))for r in A]==c
    assert shape(A,T6)==G6
    r6=[rank([f[:i]for f in G6.values()])for i in (11,12,13)]
    assert r6==[11,11,12]
    w2=rect([f[:11]for f in G6.values()],[-f[11]for f in G6.values()],11,F,True)+[F(1)]
    assert all(not eq(w2,f[:12])for f in G6.values())
    PP=shape(A[:12],catalog(7))
    assert any(eq(w2,f)for t,f in PP.items()if size(t)==7)
    for i in range(12,18):
        rho=prod(c[i]-a for a in [F(0),F(str(e)),*c[7:12]])
        A[i]=[u+(rho*w2[k]if k<12 else F(0))for k,u in enumerate(A[i])]
    assert A[12][11] and shape(A,T6)==G6 and [sum(r,F(0))for r in A]==c
    taps.append(w2)
    log('Independent literal actuators through grades six, six, seven, with causal degree-five/six/seven multipliers.')
    # Actual first-nine donor map reproduces early and later ANALYTIC
    # rows. All actual early rough values are retained in shape recursion.
    iraw=[0]+list(range(7,18))
    raw=[c[i]for i in iraw]
    ndf=lambda q,z:prod(q-u for k,u in enumerate(z)if k!=z.index(q))
    # Zero origin term; nonzero at all ordinary columns.
    zz=[r*(r-zeta)/ndf(r,raw)for r in raw]
    d=[zz[0]]+[F(0)]*6+zz[1:]
    assert len(A)==len(d)==18 and d[-1]
    assert not sum(d)and eq(d,[u**9 for u in c])==1
    lam=1/d[-1]
    late=[(B[i]if i<7 else F(0))+lam*u for i,u in enumerate(d)]
    A.append(late);c.append(F(str(e)))
    assert sum(late)==F(str(e))and late[-1]==1
    raw=[c[0]]+c[7:]
    rr=[(r-zeta)/ndf(r,raw)for r in raw]
    Nu=[rr[0]]+[F(0)]*6+rr[1:]
    Nu1=[a*v for a,v in zip(Nu,c,strict=True)]
    assert any(Nu)and any(Nu1)and Nu[-1]
    log('Strict x,y taps and grade-six donor rank; a_yx',pol(qF(A[8][7]),xr).show(),
        '; first actual x size-five primitive defect',w)
    log('True late unit donor, nonzero higher input and two scalar candidates.')
    return A,c,Nu,Nu1,d,B,p,w,lam,taps
def full(q):
    A,c,Nu,Nu1,d,B,m,w,lam,taps=q
    ts=catalog(10);f=shape(A,ts)
    assert len(f)==1205
    assert all(not(eq(Nu,r)or eq(Nu1,r))for r in f.values())
    assert all(not eq(d,r[:-1])for t,r in f.items()if size(t)<=9)
    aug=tuple([()]*9)
    assert eq(d,f[aug][:-1])==1
    # Inspect the actual grade-eleven responses, not just a formal degree.
    u=(aug,);t=(w,w);u0=((),)*10
    f1=shape(A,ts+[u,t,u0])
    v=f1[u]
    assert v[-1]-10*eq(B,f[aug][:7])==10*lam and lam
    assert not eq(Nu,f1[u0])and eq(Nu1,f1[u0])==1
    assert eq(Nu,f1[t])
    log('All 1205 actual V10 profiles killed by each independent carrier; late grade11 differs and no combination kills V11.')
if __name__=='__main__':full(exact())
