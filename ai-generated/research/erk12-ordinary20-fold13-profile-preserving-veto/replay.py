
from pathlib import Path
from hashlib import sha256
from os import environ
from runpy import run_path
from itertools import product
from functools import cache
from math import prod
from fractions import Fraction as Fr
import sys
from flint import arb,arb_mat,fmpq as Q,fmpq_mat as QM,ctx
R=Path(environ.get('RK_RESEARCH_DIR','/tmp/rk-moving/ai-generated/research'))
S=R/'erk12-f9-offmesh-interleaved-repeat-twelve'
assert sha256((S/'MANIFEST.sha256').read_bytes()).hexdigest()=='dbf63353acd9a9101f0c666e6408ea8ab0495a163ff77ebfbd8e8bd7a51d8fb6'
for line in (S/'MANIFEST.sha256').read_text().splitlines():
    h,f=line.split('  ');assert sha256((S/f).read_bytes()).hexdigest()==h,f
sys.path.insert(0,str(S))
from literal import actual
from physical import physical,FWD
from trees import part_levels,name,size,den
def refined_original_box():
    from bound import contract,core,unpack,AD,ORDER,A_FIXED,guard
    from flint import fmpq_mat
    X=contract(False)
    Z=arb(0)
    eye=[[arb(i==j)for i in range(6)]for j in range(6)]
    def scope(xs):
        return core(unpack([AD(x,e)for x,e in zip(xs,eye,strict=True)],AD),ORDER,AD(A_FIXED),AD,guard)[0]
    for _ in range(3):
        C=[x.mid()for x in X]
        Fc,Fx=scope(C),scope(X)
        R=fmpq_mat([[x.mid().fmpq()for x in e.d]for e in Fc]).inv()
        Xm=[x-c for x,c in zip(X,C)]
        Y=[]
        for i in range(6):
            Y.append(C[i]-sum((arb(R[i,j])*Fc[j].value for j in range(6)),Z)
                   +sum(((eye[i][k]-sum((arb(R[i,j])*Fx[j].d[k]for j in range(6)),Z))*Xm[k]
                         for k in range(6)),Z))
        X=Y
    assert max(x.rad()for x in X)<arb('1e-180')
    print('refined the same certified six-variable real root to radius < 1e-180')
    return X

A,b=physical(actual(refined_original_box(),verbose=False),check=False)
A,b=[[x.v for x in row]for row in A],[x.v for x in b]
ca=[sum(row,arb(0))for row in A]
@cache
def T(n):
    return tuple(t for L in part_levels(n)for t in L)
def pad(a,m,z=arb(0)):return list(a)+[z]*(m-len(a))
def unscaled(A,zero,one):
    @cache
    def F(t):return [prod((Z[j]for Z in (U(ch)for ch in t)),start=one)for j in range(len(A))]
    @cache
    def U(t):return [sum((a*b for a,b in zip(row,F(t))),zero) for row in A]
    return F,U
front=run_path(str(FWD))
A9=front['front']()[0]
A9=[[Q(x.numerator,x.denominator)/2 for x in row]for row in A9]
c9=[sum(row,Q(0))for row in A9]
F9,_=unscaled(A9,Q(0),Q(1))
def select(a,rank):
    J=[];G=[]
    for i,u in enumerate(a):
        if rank(G+[u])>len(J):J.append(i);G.append(u)
    return J,G
D={}
for n in (5,6):
    td=T(n)
    V=[[x*Q(den(t),size(t))-c**(size(t)-1)for x,c in zip(F9(t),c9,strict=True)]for t in td]
    I,G=select(V,lambda v:QM(v).rank())
    D[n]=G
    print('exact forward defect',n,'rank',len(G),'pivot trees',[name(td[i])for i in I])
def fold(i,j):
    assert i<j<len(A)
    W=[];w=b[:]
    w[i]+=w[j];w.pop(j)
    for k,row in enumerate(A):
        if k==j:continue
        rr=row[:]
        if k>j:rr[i]+=rr[j];rr.pop(j)
        W.append(rr)
    assert all(len(row)==k for k,row in enumerate(W))
    return W,w
def constraints(K,n,co):
    if K>=9:
        return [[c**i for c in co[:K]]for i in range(n)]+[[arb(x)for x in row]+[arb(0)]*(K-9)for row in D[n]]
    _,V=select([F9(t)[:K]for t in T(n)],lambda v:QM(v).rank())
    return [[arb(x)for x in row]for row in V]
def kernel(AA):
    n=len(AA[0]);r=len(AA)
    # Deterministic interval column pivoting.
    M=[list(a)for a in AA];J=list(range(n));p=[]
    for k in range(r):
        if k>=n:return []
        i,j=max(product(range(k,r),range(k,n)),key=lambda ij:float(M[ij[0]][ij[1]].abs_lower()))
        if 0 in M[i][j]:
            # The pure moment/forward defect rows above are an exact spanning set,
            # but not necessarily independent for a small K.
            raise ValueError('unearned constraint rank',k,r)
        M[k],M[i]=M[i],M[k];J[k],J[j]=J[j],J[k]
        for u in M:u[k],u[j]=u[j],u[k]
        m=M[k][k]
        M[k]=[x/m for x in M[k]];M[k][k]=arb(1)
        for i in range(r):
            if i==k:continue
            x=M[i][k];M[i]=[u-x*v for u,v in zip(M[i],M[k],strict=True)];M[i][k]=arb(0)
    ret=[]
    for j in range(r,n):
        z=[arb(0)]*n
        z[J[j]]=arb(1)
        for i in range(r):z[J[i]]=-M[i][j]
        ret.append(z)
    return ret

def dot(a,b):
    return sum((u*v for u,v in zip(a,b,strict=True)),arb(0))
def normN(t):
    return arb(Q(den(t),size(t)))
def Cmat(K,model='full'):
    r=len(K);n=len(K[0]);V=[list(row)for row in K];I=list(range(r));J=list(range(n));m=[]
    for k in range(min(r,n)):
        i,j=max(product(range(k,r),range(k,n)),key=lambda ij:float(V[ij[0]][ij[1]].abs_lower()))
        if 0 in V[i][j]:break
        I[k],I[i]=I[i],I[k];V[k],V[i]=V[i],V[k]
        J[k],J[j]=J[j],J[k]
        for q in V:q[k],q[j]=q[j],q[k]
        a=V[k][k]
        m.append(a)
        V[k]=[x/a for x in V[k]]
        for i in range(k+1,r):
            x=V[i][k];V[i]=[a-x*b for a,b in zip(V[i],V[k],strict=True)]
            V[i][k]=arb(0)
    return I[:len(m)],J[:len(m)],m




Dref=front['front']()[1]
# Physical rho=1/2; the first-nine vector columns are normalized here.
Dphys=[[Q(v.numerator,v.denominator)*2**j for v in row]for j,row in enumerate(Dref)]
def qdot(a,b):return sum((u*v for u,v in zip(a,b,strict=True)),Q(0))
def polyval(p,x,z):
    v=z
    for a in reversed(p):v=v*x+a
    return v
def hpoly(t):
    n=size(t);M=[a*Q(den(t),n)for a in F9(t)]
    H=[-qdot(row,M)for row in Dphys]+[Q(0)]*6
    H[n-1]+=1
    for x in (Q(0),Q(1,4),Q(1,2)):assert polyval(H,x,Q(0))==0
    return H
HT={}
for d in range(6,12):
    Ts=[t for t in T(d)if 6<=size(t)and all(size(v)<=5 for v in t)]
    p=[hpoly(t)for t in Ts]
    ii,B=select(p,lambda u:QM(u).rank())
    HT[d]=[(Ts[i],v)for i,v in zip(ii,B)]
assert [len(HT[d])for d in range(6,12)]==[2,4,5,6,7,8]
print('exact short big-child discrepancy rank cumulative 6..11:',[len(HT[d])for d in range(6,12)])
def fit_firstlevel(i,j,zero_mate=False):
    W,w=fold(i,j);co=[sum(row,arb(0))for row in W];c=co[9:];N=len(c)
    # Optionally make the surviving later mate output-silent, without deleting it.
    if zero_mate:
        h,k=((15,16)if j==19 else (12,18))
        w[h]+=w[k];w[k]=arb(0)
    bw=w[9:]
    J=[(i,k)for i in range(N)for k in range(i)if not bw[i].is_zero()]
    assert all(0 not in bw[i]for i,k in J)
    xi=[a-b for a,b in zip(pad(A[j],20),pad(A[i],20),strict=True)]
    # Construct the exact RHS by comparing the true weighted response before and after deletion.
    B0=[pad(row[9:],N)for row in W[9:]]
    U=arb(0);M=[];V=[]
    for r in range(6):
        for t,H in HT[11-r]:
            hc=[polyval(list(map(arb,H)),x,U)for x in c]
            rr=[bw[i]*c[i]**r*hc[k]for i,k in J]
            # Compare suffix weighted rows directly; all retained profiles for simple t are unchanged.
            orig=U
            for a in range(9,20):
                rt=sum((b0*polyval(list(map(arb,H)),ca[k],U)for k,b0 in enumerate(A[a])if k>=9),U)
                orig+=b[a]*ca[a]**r*rt
            have=sum((bw[a]*c[a]**r*dot(B0[a],hc)for a in range(N)),U)
            y=orig-have
            if not zero_mate:
                y2=b[j]*ca[j]**r*sum((xi[k]*polyval(list(map(arb,H)),ca[k],U)for k in range(9,20)),U)
                assert 0 in y-y2
            M.append(rr);V.append(y)
    I,K,p=Cmat([r+[y]for r,y in zip(M,V,strict=True)])
    I0,K0,p0=Cmat(M)
    print('first-level fold',i+1,j+1,'zero mate',zero_mate,'shape 32 x',len(J),'ranks',len(p0),len(p),flush=True)
    if len(p0)==32:
        M1=arb_mat([[M[i][k]for k in K0]for i in range(32)])
        D0=M1.det()
        assert 0 not in D0
        print('first-level determinant enclosure',D0.str(12),'min pivot',min(abs(t).abs_lower()for t in p0).str(12))
        # Exact over the field of the certified real root. Arb solve encloses the unique chosen basic solution.
        sol=M1.solve(arb_mat(32,1,V))
        avail=[j for j in range(len(J))if j not in K0]
        Qn=M1.solve(arb_mat([[M[i][k] for k in avail]for i in range(32)])) if avail else None
        val=[arb(0)]*len(J)
        for r,k in enumerate(K0):val[k]=sol[r,0]
        null=[]
        for l,a in enumerate(avail):
            k=[arb(0)]*len(J);k[a]=arb(1)
            for r,j in enumerate(K0):k[j]=-Qn[r,l]
            null.append(k)
        assert all(0 in dot(row,val)-target for row,target in zip(M,V))
        assert all(0 in dot(row,q)for row in M for q in null)
        print('certified nonseparated first-level solution; free tap rank',len(null),'max |particular shift|',max(map(abs,val)).str(10))
        return W,w,c,bw,J,B0,val,null
    return W,w,c,bw,J,B0,None,[]

def deep_model(i,j,zero):
    W,w,c,bw,J,B0,tabs,NU=fit_firstlevel(i,j,zero)
    S=len(c); zz=arb(0); oo=arb(1)
    def Btap(v,old=None):
        R=[[zz]*S for _ in range(S)]if old is None else [u[:]for u in old]
        for (i,j),z in zip(J,v,strict=True):R[i][j]+=z
        return R
    Bx=Btap(tabs,B0)
    V0=[Btap(v)for v in NU]
    if zero:
        drop_mate=7 if j==19 else 9
        for k in range(drop_mate):
            L=Btap([zz]*len(J));L[drop_mate][k]=oo;V0.append(L)
    def adj(B):return [dot(bw,z)for z in zip(*B)]
    q0=adj(Bx);Q1=[adj(v)for v in V0]

    if j==19:
        jm=6
        BB=[[zz]*S for _ in range(S)]
        BB[8][6]=1/bw[8];BB[8][7]=-1/bw[8]
    else:
        jm=8
        def K(x):return x*(x-Q(1,4))*(x-Q(1,2))
        p=[1/(K(x)*prod((x-y for l,y in enumerate(c[:-1])if l!=k),start=oo))for k,x in enumerate(c[:-1])]
        BB=[[zz]*S for _ in range(S)]
        BB[-1]=[v/(p[jm]*bw[-1])for v in p]+[zz]
    im=max(range(len(V0)),key=lambda k:float(Q1[k][jm].abs_lower()))
    assert 0 not in Q1[im][jm]
    q1=adj(BB)
    V=[[[u-r*a for u,a in zip(v,w,strict=True)]for v,w in zip(R,BB,strict=True)]
       for k,R in enumerate(V0)if k!=im for r in [Q1[k][jm]]]
    assert all(all(0 in x for x in adj(R))for R in V)
    def coeff(T0):
        nf=size(T0);f0=[a*Q(den(T0),nf)for a in F9(T0)]
        D=[qdot(row,f0)for row in Dphys]
        return f0,D
    @cache
    def I0(t):
        _,D=coeff(t)
        p=[Q(0)]+[a/(j+1)for j,a in enumerate(D)]
        return [polyval(list(map(arb,p)),x,zz)for x in c]
    @cache
    def D0(t):
        _,D=coeff(t)
        return [polyval(list(map(arb,D)),x,zz)for x in c]
    def bmul(B,h):return [dot(r,h)for r in B]
    def mprod(a,b):return [x*y for x,y in zip(a,b,strict=True)]
    def diff(a,b):return [x-y for x,y in zip(a,b,strict=True)]
    def sn(a,s):return [s*x for x in a]
    print('outer unary exact projection coordinate',jm,'baseline',q0[jm].str(8),'free y',len(V))
    dim=len(V)
    LIST=[]
    TS=[]
    for H in T(12):
        if len(H)!=1:continue
        u=H[0]
        bb=[b for b in u if size(b)>5]
        if not bb:continue
        t,=bb
        if any(size(b)>5 for b in t):continue
        r=size(u)-1-size(t)
        hh=sn([polyval(list(map(arb,hpoly(t))),x,zz)for x in c],size(t))
        f=[x**r for x in c]
        po=mprod(f,sn(I0(t),size(t)))
        pp0=diff([a+b for a,b in zip(po,mprod(f,bmul(Bx,hh)),strict=True)],D0(u))
        pp1=mprod(f,bmul(BB,hh))
        PP=[mprod(f,bmul(v,hh))for v in V]
        n=size(H)
        nf,_=coeff(H)
        baseline = dot(w[:9],[arb(a)for a in nf])+size(u)*dot(bw,I0(u))
        cc0=(arb(Q(1,n))-baseline)/size(u)
        rhs=[cc0-dot(q0,pp0),-dot(q0,pp1)-dot(q1,pp0),-dot(q1,pp1)]
        aa=([dot(q0,v)for v in PP],[dot(q1,v)for v in PP])
        LIST.append((aa,rhs));TS.append(H)
    return LIST,TS,V,Bx,BB,J,q0,q1





def final_veto(quiet):
    keep,drop=12,19
    L,TS,N,Bx,Axis,J,q0,q1=deep_model(keep,drop,quiet)
    _,w=fold(keep,drop);bw=w[9:];Z=arb(0)
    if quiet:bw[6]+=bw[7];bw[7]=Z
    assert 0 not in bw[6]+bw[7]
    center=(bw[6]*q0[7]-bw[7]*q0[6])/(bw[6]+bw[7])
    A0=[[a+center*d for a,d in zip(v,s,strict=True)]for (v,s),y in L]
    A1=[s for (v,s),y in L]
    Y0=[y[0]+center*y[1]for (v,s),y in L]
    Y1=[y[1]for (v,s),y in L]
    assert len(L)==1060 and len(N)==12
    assert all(0 in y[2]for (v,s),y in L) # Exact zero because the axis sees only equal samples.
    X=[a+b+[y1,y0]for a,b,y1,y0 in zip(A0,A1,Y1,Y0,strict=True)]
    I,J,p=Cmat(X)
    assert len(p)==12 and 25 in J
    det=arb_mat([[X[k][l]for l in J]for k in I]).det()
    assert 0 not in det
    print('quiet later mate',quiet,'original augmented horizontal minor',det.str(15))
    print('zero-based rows of original outer-unary cohort',I)
    print('zero-based columns (A0, A1, y1, y0)',J)
final_veto(False)
final_veto(True)
print('the 20-to-13 fold with literal profiles through size six admits no exact real order-12 repair')
