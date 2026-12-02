"""Rebuild actual reverse rows from guaranteed original gates, not formal polynomials alone."""
from math import prod
from itertools import product
from fractions import Fraction as F
from arbnum import Ball as B
from model import I,ev,dot,solve,cardinal
from bound import contract,unpack,A_FIXED,ORDER
from gates import core,fit
from flint import ctx
IR=(2,3,6,7,8,9,10,11,12,13,14)
RA=(2,3,4,6,7,8,9,10,11,12)
RD=RA[:7]
EPS=F(1,10**28)
def eq(a,b=0):
    d=a-b
    assert 0 in B(d).v and abs(B(d))<B(EPS),(a,b,d)
def guard(x):
    assert bool(B(x)),x
def actual(box=None,verbose=True,require=True):
    if box is None:box=contract(False)
    ctx.prec=900
    U=unpack(list(map(B,box)),B)
    tau,s,t,r,x=U[:5]
    a=B(A_FIXED);Z,O=B(0),B(1)
    e,proj=core(U,ORDER,a,B,guard)
    if require:
        for y in e:eq(y)
    T=proj['T'];Y=[T0/tau for T0 in T];d=proj['d']
    gamma=proj['gamma'];mass=proj['mass']
    rho=1-a;do=proj['dc']
    ry=[Z]*15;dz=ry[:]
    for i,j in enumerate(IR):
        ry[j]=Y[i]
        if i<9:dz[j]=d[i]
    for i in (4,5):ry[i]=t;dz[i]=do
    ds=dz[3]
    al=t/(2*(t-2*s))
    beta=B(F(2,3))+al*(4*s/3-2)
    e2=lambda z:B(F(2,3))+beta*(z-1)
    Ls=s*s/2+ds
    p=(t**3/3+e2(t)*do-t*t/2-do)/(s*(s-1))
    p0=t*t/2+do-s*p
    G=fit([O,s,t],[B(F(1,2)),(Ls-s**4/4)/ds,(p0+p*s**3-t**4/4)/do],B)
    H=fit([O,s,t],[Z,-Ls/(2*ds),(-p0/2+s*ds*p)/do],B)
    X=[ry,[y*y for y in ry],dz,[y**3 for y in ry],
             [y*z for y,z in zip(ry,dz,strict=True)],[y**4 for y in ry],
             [y*y*z for y,z in zip(ry,dz,strict=True)]]
    R=[[],[Z]]
    def row(i,ix,vs):
        assert len(R)==i
        b=[Z]*i
        for j,v in zip(ix,vs,strict=True):
            assert 0<j<i
            b[j]+=v
        b[0]=ry[i]-sum(vs)
        R.append(b)
    def read(i,n,target):
        b=solve([[v[j]for j in RA[:n]]for v in X[:n]],target[:n])
        row(i,RA[:n],b)
    row(2,[],[])
    row(3,[2],[Ls])
    row(4,[2,3],[p0,p])
    row(5,[2,3],[p0,p])
    xt=lambda i:[ry[i]**2/2+dz[i],ry[i]**3/3+e2(ry[i])*dz[i],al*(ry[i]-1)*dz[i],
                 ry[i]**4/4+ev(G,ry[i])*dz[i],ev(H,ry[i])*dz[i]]
    for i in (6,7,8):
        f=xt(i)
        read(i,i-3,f)
        if require:
            for v,w in zip(X[:5],f,strict=True):eq(dot(v,R[i]),w)
    true=lambda i,j:dot(X[5+j],R[i])-(ry[i]**5/5 if j==0 else Z)
    PC=[fit(Y[:5],[gamma[j]*true(i,f)for j,i in enumerate(IR[:5])],B)for f in range(2)]
    for i in (9,10,11,12):
        j=IR.index(i)
        f=xt(i)+[(ry[i]**5/5 if h==0 else Z)+ev(P,ry[i])/gamma[j]for h,P in enumerate(PC)]
        read(i,min(i-3,7),f)
        if require:
            for v,w in zip(X,f,strict=True):eq(dot(v,R[i]),w)
    row(13,[],[])
    row(14,[],[])
    # Independent direct original action on all three new highest inputs.
    mp=(2*(t-2)*(s*t-2*s-t*t+t))/(t*t)
    qp=1/(t-2)
    top=[]
    for i in range(15):
        gp=true(i,0);hp=true(i,1)
        top.append(mp*(hp-qp*gp)-gp)
    VV=[[y**5 for y in ry],[y**3*z for y,z in zip(ry,dz,strict=True)],top]
    a0=[w*(1-z)*(a-z)*2*((1+a)/2-z)for w,z in zip(mass,T,strict=True)]
    r0=[(2*(1-z)/rho-1)**2 for z in T]
    wb=[[sum(a0[j]*r0[j]**h*(dot(v,R[i])-(ry[i]**6/6 if m==0 else Z))
                     for j,i in enumerate(IR[:9])) for m,v in enumerate(VV)]for h in (0,1)]
    mods=[]
    for j in (10,11):
        c=solve([[v[k]for k in RD]for v in X],[-v[j]for v in X])
        mods.append([(j,O),*zip(RD,c,strict=True)])
    A,C=[[sum(z*w[i]for i,z in p)for w in VV]for p in mods]
    pivot=max(range(3),key=lambda j:float(abs(A[j])))
    guard(A[pivot])
    D=[x-r0[8]*y for x,y in zip(wb[1],wb[0],strict=True)]
    dc=D[pivot]/A[pivot]
    if require:
        for x,y in zip(D,A,strict=True):eq(x,dc*y)
    w=[x-dc*y/(r0[7]-r0[8])for x,y in zip(wb[0],A,strict=True)]
    Q=[(i,j,A[i]*C[j]-A[j]*C[i])for i,j in ((0,1),(0,2),(1,2))]
    i,j,b=max(Q,key=lambda q:float(abs(q[2])))
    guard(b)
    H0=solve([[a0[8]*l,a0[8]*m]for l,m in ((A[i],C[i]),(A[j],C[j]))],[-w[i],-w[j]])
    pay=( [-dc/(a0[7]*(r0[7]-r0[8])),Z], H0 )
    for i,p in zip((11,12),pay,strict=True):
        for c,z in zip(mods[:1] if i==11 else mods,p[:1] if i==11 else p,strict=True):
            for j,v in c:
                assert j<i
                R[i][j]+=z*v
                R[i][0]-=z*v
    if verbose:
        print('Actual chronological reverse rows: original 5- and 7-input pivots, original three top-input debt corrections')
    return dict(T=T,Y=Y,ry=ry,d=dz,R=R,mass=mass,rho=rho,q=tau,g=proj['GG'],gamma=gamma,
                a=a,nu=proj['nu'],ell=do/(d[2]*gamma[2]),mu=proj['mu']/tau)

def words(B0,verbose=True):
    Y,T,G,R,rho,m=(B0[k]for k in ('ry','T','gamma','R','rho','mass'))
    a=[w*(1-t)*(1-t-rho)*(2-2*t-rho)for w,t in zip(m,T,strict=True)]
    c=[(2*(1-t)/rho-1)**2 for t in T]
    D={():([B(1)]*15,[B(1)])}
    z=B(0)
    for n in range(1,7):
        for w in product('LY',repeat=n):
            v,p=D[w[1:]]
            U,P=([dot(row,v)for row in R],I(p))if w[0]=='L'else ([x*y for x,y in zip(Y,v,strict=True)],[z]+p)
            D[w]=U,P
            eq(U[0],U[1]);eq(U[4],U[5])
            q=[U[j]-ev(P,Y[j])for j in IR]
            if n<=5:
                ff=fit([Y[IR[i]]for i in range(n)],[G[i]*q[i]for i in range(n)],B)
                for i in range(9):eq(ev(ff,Y[IR[i]]),G[i]*q[i])
                eq(q[2]*G[2]*B0['ell']+B0['nu']*ev(ff,B0['mu']),U[4]-ev(P,Y[4]))
            else:
                eq(dot(a,q))
                eq(dot([x*y for x,y in zip(a,c,strict=True)],q))
    assert len(D)==127
    if verbose:
        print('All 127 original clock/unary words checked, including all 128 source/length-six combinations')
    return D

if __name__=='__main__':words(actual())
