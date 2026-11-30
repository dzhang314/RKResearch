"""Exact repeated truthful B6 with a live affine echo of true high stage profiles."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-single-b6-rank-one-residue-ten'))
from rankone import *
from mode import rect
from gate import sol
from math import prod
from collections import namedtuple
from time import perf_counter
T0=perf_counter()
def log(*p):print(round(perf_counter()-T0,2),*p,flush=True)
FIX=[x,y,z,*map(Q,['57/100','81/100','97/100'])]
Base=namedtuple('Base','A c b p AZ bZ pZ X bt nu nuz V J F0 h N')
Out=namedtuple('Out','base A extra late lz ea eaz split factor d V8rank')
def linear_ingress(J):
    A=[[C(E*Q(q))for q in r.split()]for r in rows]
    B=[C(E*Q(q))for q in weights.split()]
    G=tree(A,T6,H);assert all(eq(B,G[t])==C(E**size(t)/size(t))for t in T6)
    A.append(B)
    G=tree(A,T5,H);q=aliases(G,T5)
    assert len(q)==1 and not s.integrate(next(iter(q)).as_expr(),(X,0,x))
    for q in (x,y):
        G=tree(A,T5,H);A.append(solve(list(G.values()),[C(q**size(t)/size(t))for t in T5],H))
    G=tree(A,T6,H);q=aliases(G,T6)
    assert len(q)==1 and rankpairs(A,T6)==(10,11)
    Ix=s.integrate(next(iter(q)).as_expr(),(X,0,X))
    d=[[sum(r*u for r,u in zip(A[i],G[t]))-C(c**size(t)/size(t))for t in T6]
       for i,c in [(8,x),(9,y)]]
    assert rnk(d)==2
    a0=P(X*(X-E))*J
    L=[Ix.subs(X,q)/a0.eval(q)for q in (x,y,z)]
    u=(L[2]-L[1])/(L[0]-L[1])
    v=(y-z)/(y-x)
    zeta=(v*x-u*z)/(v-u)
    F0=P(X-zeta)
    assert all(F0.eval(q) for q in [0,E,1,*FIX]) and not J.eval(zeta)==0
    assert u==(1/F0.eval(z)-1/F0.eval(y))/(1/F0.eval(x)-1/F0.eval(y))
    A.append(solve(list(G.values()),[C(z**size(t)/size(t)+a0.eval(z)*(u*p/a0.eval(x)+(1-u)*q/a0.eval(y)))
                                    for t,p,q in zip(T6,*d,strict=True)],H))
    assert rankpairs(A,T6)==(11,11)
    log('Actual linear-pole z ingress, exact donor rank 11; pole',zeta)
    return A,d,F0,a0

def baseline():
    J,W=gauss();A,d,F0,h=linear_ingress(J)
    B6=nod(FIX)
    R3=(-F0*P(1-X)*s.invert(B6*W,J)).rem(J)
    V=J+EPS*R3;N=B6*V
    assert (N*W+EPS*F0*P(1-X)).rem(J).is_zero
    assert V.gcd(J*B6*F0*P(X*(X-E)*(1-X))).degree()==0
    alg.MOD=FP([FQ(str(v))for v in co(V)]);lp.cache_clear()
    t=F(FP([0,1]))
    bfun=lambda q:EPS*pe(F0,q)/(q*(q-E)*pe(J*N.diff(),q))
    bb=bfun(t);b=[bfun(q)for q in FIX]
    assert bb/bb==1 and all(b)
    G=s.Matrix(3,3,lambda i,j:[Q(0),E,Q(1)][j]**i)
    b0,be,bt=G.inv()*s.Matrix([Q(1,i+1)-sum(v*q**i for v,q in zip(b,FIX,strict=True))-trace(bb*t**i)for i in range(3)])
    assert b0 and be and bt
    power,g1,g0=wdec(A,d,F0,h)
    for q in FIX[3:]:A.append(pad(list(map(C,row(q,power,g1,g0,F0,h))),len(A)))
    AZ=row(t,[list(map(lambda f:F(str(f)),r))for r in power],list(map(lambda f:F(str(f)),g1)),
           list(map(lambda f:F(str(f)),g0)),F0,h)
    A=[[Q(str(v))for v in a]for a in A]
    c=list(map(sum,A));b=[b0]+[Q(0)]*6+[be]+b
    p=[u*(1-x)for u,x in zip(b,c,strict=True)];pz=bb*(1-t)
    assert len(A)==len(c)==len(p)==14 and c[8:]==FIX
    U=P(X*(X-E))*N
    r=lambda t:pe(F0,t)/pe(U.diff(),t)
    nu=[r(Q(0))]+[Q(0)]*6+[r(E)]+[r(u)for u in FIX];nuz=r(t)
    assert all(nu[i]for i in [0,7,*range(8,14)])and nuz/nuz==1
    for i in range(12):
        assert eq(b,[u**i for u in c])+trace(bb*t**i)+bt==Q(1,i+1)
        if i<=10:assert eq(p,[u**i for u in c])+trace(pz*t**i)==Q(1,(i+1)*(i+2))
        if i<=5:
            for hm in (h,h*s.invert(F0,U)):
                vv=[Q(0)]*8+[hm.eval(u)*u**i for u in FIX]
                vvz=pe(hm,t)*t**i
                assert not(eq(b,vv)+trace(bb*vvz))
                if i<=3:assert not(eq(nu,vv)+trace(nuz*vvz))
    return Base(A,c,b,p,AZ,bb,pz,t,bt,nu,nuz,V,J,F0,h,N)

def prof(B,A,extra,L,Lz,e,ez,T,maxstore=100):
    D={};V={}
    late=bool(L);end=bool(e)
    for t in T:
        n=size(t)
        if n>maxstore+1 and any(size(u)>6 for u in t):continue
        f=[prod(V[u][0][i]for u in t)for i in range(14)]
        g=prod((V[u][1]for u in t),start=F(1))
        l=prod(V[u][2]for u in t)if late else 0
        q=prod(V[u][3]for u in t)if end else 0
        D[t]=(f,g,l,q)
        if n>maxstore:continue
        V[t]=([n*(sum(u*f[j]for j,u in enumerate(r))+(trace(extra[i-11]*g)if i>=11 else 0))for i,r in enumerate(A)],
              n*sum(u*v for u,v in zip(B.AZ,f[:11],strict=True)),
              n*(eq(L,f)+trace(Lz*g))if late else 0,
              0)
        if end:
            evL,endZ=ez
            V[t]=(V[t][0],V[t][1],V[t][2],n*(eq(e,f)+trace(endZ*g)+evL*l))
    return D,V

def cont():
    B=baseline();A=[list(x)for x in B.A];c=B.c;X=B.X
    Ds=catalog(7)
    ex=[F(0)]*3;D,_=prof(B,A,ex,[],None,[],None,Ds)
    nu,nuz=B.nu,B.nuz
    g=[u*(v-E)for u,v in zip(nu,c,strict=True)];gz=nuz*(X-E)
    h=[u*v for u,v in zip(g,c,strict=True)];hz=gz*X
    def adj(w,wz):
        return ([sum(w[i]*A[i][j]for i in range(j+1,14))+(trace(wz*B.AZ[j])if j<11 else 0)for j in range(14)],
                sum(u*v for u,v in zip(ex,w[11:],strict=True)))
    d,dz=adj(g,gz);assert not dz and not d[-1]
    A[-1]=[a-u/g[-1]for a,u in zip(A[-1],d[:-1],strict=True)]
    assert adj(g,gz)==([Q(0)]*14,F(0))
    f,fz=adj(h,hz)
    vv=[-(eq(f,r)+trace(fz*q))for r,q,_,_ in D.values()]
    M=[r[:12]+[trace(q*X**i)for i in range(4)]for r,q,_,_ in D.values()]
    aa=rect(M,vv,14,Q,True)
    u,v=sol([g[-2:],h[-2:]],[Q(0),Q(1)])
    for i,k in ((12,u),(13,v)):
        for j in range(12):A[i][j]+=k*aa[j]
        ex[i-11]+=F(aa[12:])*k
    assert adj(g,gz)==([Q(0)]*14,F(0))
    f,fz=adj(h,hz);assert all(not(eq(f,r)+trace(fz*q))for r,q,_,_ in D.values())
    # True independent transfer with unit tap to the physical w=.57:
    # both rows may read this previous donor, and the correction must
    # vanish on EVERY original true grade-seven input.
    M=[r[:11]+[trace(q*X**i)for i in range(4)]for r,q,_,_ in D.values()]
    aa=rect(M,[-r[11]for r,_,_,_ in D.values()],14,Q,True)
    half=[Q(1),-g[-2]/g[-1]];assert sum(u*v for u,v in zip(half,g[-2:],strict=True))==0
    for i,k in enumerate(half,12):
        for j in range(11):A[i][j]+=k*aa[j]
        A[i][11]+=k
        ex[i-11]+=F(aa[11:])*k
    assert adj(g,gz)==([Q(0)]*14,F(0))
    f,fz=adj(h,hz);assert all(not(eq(f,r)+trace(fz*q))for r,q,_,_ in D.values())
    # The two-row corrections alone can erase the grade-seven read.
    # Three genuine receivers retain an independent response direction
    # while keeping both gA full zero and hA zero on actual V7.
    d,dz=adj(nu,nuz)
    if not any(eq(d,r)+trace(dz*q)for t,(r,q,_,_)in D.items()if size(t)==7):
        ff=[(r,q)for t,(r,q,_,_)in D.items()if size(t)<=6]
        for k in range(4):
            vv=X**k
            q0=rect([r[:11]for r,_ in ff],[-trace(vv*u)for _,u in ff],11,Q,True)
            if any(eq(q0,r[:11])+trace(vv*q)for t,(r,q,_,_)in D.items()if size(t)==7):
                break
        else:raise AssertionError('no independent actual grade-seven donor direction')
        s0=sol([g[-3:],h[-3:],nu[-3:]],[Q(0),Q(0),Q(1)])
        for i,k in enumerate(s0,11):
            for j in range(11):A[i][j]+=k*q0[j]
            ex[i-11]+=vv*k
    assert adj(g,gz)==([Q(0)]*14,F(0))
    f,fz=adj(h,hz);assert all(not(eq(f,r)+trace(fz*q))for r,q,_,_ in D.values())
    A0=[[a-b for a,b in zip(r,u,strict=True)]for r,u in zip(A,B.A,strict=True)]
    for t in Ds:
        if size(t)>6:break
        ff,q,_,_=D[t]
        assert all(not(eq(A0[i],ff[:i])+trace(ex[i-11]*q))for i in (11,12,13))
    d,dz=adj(nu,nuz);assert d[11]
    factor=1/d[11]
    L=[(B.A[7][i]if i<7 else Q(0))+factor*u for i,u in enumerate(d)];Lz=dz*factor
    assert L[11]==1 and sum(L)+trace(Lz)==E
    assert any(eq(d,r)+trace(dz*q)for t,(r,q,_,_)in D.items()if size(t)==7)
    assert all(not(eq(d,r)+trace(dz*q))for t,(r,q,_,_)in D.items()if size(t)<=6)
    # Split the value at the honest B6 clock between the true copies.
    split=B.b[7]/2;p_l=split*(1-E)
    a=[*B.b];a[7]-=split;p=[*B.p];p[7]-=p_l
    R,Rz=adj(a,B.bZ)
    e=[(k-u-split*v)/B.bt for k,u,v in zip(p,R,L,strict=True)]
    ez=(p_l/B.bt,(B.pZ-Rz-split*Lz)/B.bt)
    assert sum(e)+ez[0]+trace(ez[1])==1
    log('Two actual corrections: ν(C−e)A=0 full, νC(C−e)A|V7=0, literal late .57 tap 1.')
    return Out(B,A,ex,L,Lz,e,ez,split,factor,d,None)

def check(out):
    B,A,ex,L,Lz,e,ez,spl,factor,d,_=out
    T=catalog(12)
    D,V=prof(B,A,ex,L,Lz,e,ez,T,10)
    ask=[0]*4
    v9=[]
    for t,(f,q,l,h)in D.items():
        n=size(t)
        flat=all(size(x)<=6 for x in t)
        pay=eq(B.b,f)+trace(B.bZ*q)+spl*(l-f[7])+B.bt*h
        shift=eq(B.p,f)+trace(B.pZ*q)+spl*(1-E)*(l-f[7])
        if n<=10:
            ah=l-f[7]-factor*(eq(B.nu,f)+trace(B.nuz*q))
            assert not ah
        if n<=7:assert shift==Q(1,n*(n+1));ask[0]+=1
        if n<=8:assert pay==Q(1,n);ask[1]+=1
        if flat and n<=11:assert shift==Q(1,n*(n+1));ask[2]+=1
        if flat:assert pay==Q(1,n);ask[3]+=1
        if n==8 and l!=f[7]:v9.append(t)
    assert ask==[85,200,912,1653] and v9
    log('Strict real late echo actual V10 identity on all 1205 shapes; independent late V8 quotient support.')
    log('p7,b8 and flat budgets',ask,'genuine late V8 difference',v9[0])
    return v9[0]
def real(B):
    C=lambda a:list(map(QF,map(str,co(a))))
    Ranges=[('8/100','9/100'),('26/100','27/100'),('73/100','74/100'),('91/100','92/100')]
    good=lambda p:[bracket(C(p),QF(l),QF(u),150)for l,u in Ranges]
    rs,vs=good(B.J),good(B.V)
    pts=[I(QF(str(q)))for q in [0,E,1,*FIX,-B.F0.nth(0)]]+rs+vs
    assert all((u-v).sign()for i,u in enumerate(pts)for v in pts[i+1:])
    assert all(pol(C(p),r).sign()for p in (B.F0,B.J,B.N.diff())for r in vs)
    log('Oriented four disjoint real moving clocks:',*[a.show()for a in vs])
    return vs
if __name__=='__main__':
    w=cont();real(w.base);check(w)
