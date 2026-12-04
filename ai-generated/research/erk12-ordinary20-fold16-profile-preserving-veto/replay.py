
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






def outer_block(W,w,Bx,Axis,Nu,qbase,qaxis,r0):
    Z,O=arb(0),arb(1)
    c=[sum(row,Z)for row in W[9:]];bw=w[9:];N=len(c)
    def coeff(t):
        nf=size(t);f0=[a*Q(den(t),nf)for a in F9(t)]
        return f0,[qdot(row,f0)for row in Dphys]
    @cache
    def Idecode(t):
        _,F=coeff(t)
        H=[Q(0)]+[z/(j+1)for j,z in enumerate(F)]
        return [polyval(list(map(arb,H)),x,Z)for x in c]
    @cache
    def decode(t):
        _,F=coeff(t)
        return [polyval(list(map(arb,F)),x,Z)for x in c]
    def bmul(B,h):return [dot(z,h)for z in B]
    def pmul(v,w):return [a*b for a,b in zip(v,w,strict=True)]
    def xsum(v,w):return [a+b for a,b in zip(v,w,strict=True)]
    def dif(v,w):return [a-b for a,b in zip(v,w,strict=True)]
    def sc(v,k):return [k*a for a in v]
    LIST=[];T0=[]
    bmark=pmul(bw,[a**r0 for a in c])
    for H in T(12):
        l=[u for u in H if size(u)>5]
        if not l:continue
        child,=l
        if size(H)-1-size(child)!=r0:continue
        bb=[t for t in child if size(t)>5]
        if not bb:continue
        t,=bb
        if any(size(u)>5 for u in t):continue
        r=size(child)-1-size(t)
        hh=sc([polyval(list(map(arb,hpoly(t))),x,Z)for x in c],size(t))
        f=[x**r for x in c]
        pt=pmul(f,sc(Idecode(t),size(t)))
        a0=dif(xsum(pt,pmul(f,bmul(Bx,hh))),decode(child))
        a1=pmul(f,bmul(Axis,hh))
        aX=[pmul(f,bmul(v,hh))for v in Nu]
        n=size(H)
        f0,_=coeff(H)
        y0=(arb(Q(1,n))-dot(w[:9],[arb(a)for a in f0]))/size(child)-dot(bmark,Idecode(child))
        yy=[y0-dot(qbase,a0),-dot(qbase,a1)-dot(qaxis,a0),-dot(qaxis,a1)]
        A=([dot(qbase,v)for v in aX],[dot(qaxis,v)for v in aX])
        LIST.append((A,yy));T0.append(H)
    return LIST,T0

def fold16_analysis():
    i,j=15,16
    _,_,N0,B0,Axis0,_,q0,q0a=deep_model(i,j,False)
    W,w=fold(i,j);Z,O=arb(0),arb(1);bw=w[9:];c=[sum(z,Z)for z in W[9:]]
    D1=[u*(1-x)for u,x in zip(bw,c)]
    t0=D1[8]-q0[8]
    assert all(0 in (u+t0*v-h)for u,v,h in zip(q0,q0a,D1))
    Bx=[[u+t0*v for u,v in zip(r,s,strict=True)]for r,s in zip(B0,Axis0,strict=True)]
    # The earlier rank-one branch around D(1):
    L,Ts=outer_block(W,w,Bx,Axis0,N0,D1,q0a,0)
    assert all(all(0 in v for v in a) and 0 in yy[0] and 0 in yy[2]for (a,b),yy in L)
    X=[b+[yy[1]]for (a,b),yy in L]
    I0,J0,S0=Cmat(X);assert len(S0)==12
    dd=arb_mat([[X[h][k]for k in J0]for h in I0]).det()
    assert 0 not in dd
    print('forced exact D1 via outer unary pencil rank 12',dd.str(17),flush=True)
    # One marked adjoint: q(1) shift on only the first eight donors; the last two
    # receiving rows pay it while keeping the zeroth adjoint unchanged.
    C8=c[:8]
    K=lambda t:t*(t-Q(1,4))*(t-Q(1,2))
    E=[1/(K(t)*prod((t-r for j,r in enumerate(C8)if j!=i),start=O))for i,t in enumerate(C8)]
    E=[v/E[7]for v in E]+[Z,Z]
    AA=[[Z]*10 for i in range(10)]
    AA[8]=[v/((c[8]-c[9])*bw[8])for v in E]
    AA[9]=[-v/((c[8]-c[9])*bw[9])for v in E]
    qactual=lambda v,r:[dot([x*u**r for x,u in zip(bw,c,strict=True)],col)for col in zip(*v)]
    q1=qactual(Bx,1)
    ad=[qactual(v,1)[7]for v in N0]
    ip=max(range(len(ad)),key=lambda i:float(ad[i].abs_lower()));assert 0 not in ad[ip]
    N1=[[[h-ad[i]*x for h,x in zip(a,b)]for a,b in zip(M,AA)]for i,M in enumerate(N0)if i!=ip]
    assert len(N1)==11
    assert all(all(0 in u for u in qactual(Z,1))for Z in N1)

    M,Ts=outer_block(W,w,Bx,AA,N1,q1,E,1)
    assert len(M)==449 and all(0 in y[2]for a,y in M)
    return W,w,Bx,AA,N1,q1,E,M,Ts

def end_gate():
    from flint import arb_poly
    W,w,Bx,Axis,N,q,E,L,TS=fold16_analysis()
    Z,O=arb(0),arb(1)
    c=[sum(r,Z)for r in W[9:]];bw=w[9:]
    K=[Z,arb(Q(1,8)),arb(Q(-3,4)),O]
    # Monic first-grade-seven source with its first three donor samples zero.
    h7=arb_poly(K)
    for x in c[:3]:h7*=arb_poly([-x,O])

    # Chronology: donors 0,1,2 all vanish; the six receiving clocks are distinct.
    ix=list(range(4,10))
    assert all(0 not in bw[i]for i in ix)
    assert all(0 not in c[i]-c[j]for i in ix for j in ix if j<i)
    def parse(H):
        u,=(u for u in H if size(u)>5)
        t,=(t for t in u if size(t)>5)
        return (size(u)-1-size(t),t)
    def our_rhs(h,r,n):
        # All selected rows are actual roots with the indicated outer and inner marks.
        J=[i for i,H in enumerate(TS)if parse(H)[0]==r and size(parse(H)[1])<=n]
        W=[[size(parse(TS[i])[1])*v for v in hpoly(parse(TS[i])[1])]for i in J]
        I0,R=select(W,lambda l:QM(l).rank())
        K0,RR=select(list(map(list,zip(*R,strict=True))),lambda l:QM(l).rank())
        assert len(K0)==len(R)
        M=arb_mat([[arb(z)for z in rr]for rr in RR])
        v=M.solve(arb_mat(len(K0),1,[h[k]for k in K0]))
        assert all(0 in sum((arb(q[k])*v[j,0]for j,q in enumerate(R)),Z)-h[k]for k in range(11))
        return [sum((v[j,0]*L[J[a]][1][k]for j,a in enumerate(I0)),Z)for k in (0,1)]

    # Five independent first-level moments on the six receiving stages.
    U=kernel([[bw[i]*c[i]**r for i in ix]for r in range(5)])
    assert len(U)==1
    E0=[]
    for r in range(3):
        X=[c[i]**r for i in ix]
        V=[dot([q[i]*x for i,x in zip(ix,X,strict=True)],U[0]),
           dot([E[i]*x for i,x in zip(ix,X,strict=True)],U[0])]
        E0.append([arb_poly(V),arb_poly(our_rhs(h7,r,7))])
    P=E0[0][0]*E0[1][1]-E0[1][0]*E0[0][1]
    R=E0[0][0]*E0[2][1]-E0[2][0]*E0[0][1]
    assert 0 not in P[2] and 0 not in R[2]
    print('grade-seven, first three donor values zero; five moments leave one mode')
    for V in (P,R):
        print('original quadratic comparator coefficients',[x.str(16)for x in V.coeffs()])
    V=[P[k]for k in (2,1,0)];U=[R[k]for k in (2,1,0)]
    M=arb_mat([V+[Z],[Z]+V,U+[Z],[Z]+U])
    d=M.det();assert 0 not in d
    print('exact quadratics have no common root; resultant',d.str(16))
    print('the 17-to-16 fold with literal profiles through size six admits no exact real order-12 repair')
end_gate()
