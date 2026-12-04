from scalar import *
from base_root import run
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    bp,baseout=run()
B10,W,cb,Glist,r,h,nu,weighted,F0_new,DL,DP,L0,P0=baseout
G=arb_poly(Glist)
u=bp[2];z=cb[1]
d,t,s=(v.rational(19,25),v.rational(22,25),v.rational(3,5))
baseH=cb+[d,t,u];L=fun(5,arb_poly([-u,1])*G)
# Plug in the actual released scalar base; reuse the exact deficit algebra.
import scalar as S
S.d,S.t,S.u,S.s,S.G,S.L=d,t,u,s,G,L
import two_exceptions as U
U.G=G # scalar.fun is really a generic Beta integral, not a cached polynomial value
S.R5=v.nodes(cb);S.VU=S.R5(u)/s
S.A={m:[fun(m,S.R5*X**j)+fun(m,G)*S.VU*u**j for j in range(3)]for m in (2,3,4,5)}
S.N=cross(S.A[2],S.A[3])
def pp(p,t):
    out=Z
    for w in reversed(p):out=out*t+w
    return out
def attach(B,c,H,past,rest):
    rr=[r/h]+[x/h for x in past]
    tt=[(h*(pp(L0,c/h)-H)-sum((w*pp(DL,a)for w,a in zip(rest,rr[1:],strict=True)),Z))/nz(pp(DL,rr[0]))]+rest
    row=[h*pp(p,c/h)-sum((w*pp(dp,a)for w,a in zip(tt,rr,strict=True)),Z)for p,dp in zip(P0,DP)]
    ck(sum(row+tt,Z)-c)
    return B+[row+tt]
def make(eta,y,diag=True):
    x,ed,dx,lam,_=S.xprescribe(eta,diag)
    A=attach(B10,d,G(d)+ed,cb[3:],[v.rational(22),v.rational(1,100)])
    A=attach(A,t,G(t)+eta,cb[3:]+[d],[v.rational(3),v.rational(1,50),Z])
    A=attach(A,u,G(u)+s,cb[3:]+[d,t],list(map(lambda q:arb(q),["12","-.07",".085",".008"])))
    H=[G(c)+(ed if i==10 else eta if i==11 else s if i==12 else Z)for c,i in zip(baseH,I)]
    p6=lift(13,mom(baseH,H,6,0,6))
    HH=H+[G(x)+dx]
    q5=lift(14,mom(baseH+[x],HH,6,1,5))
    r4=lift(14,mom(baseH+[x],HH,6,1,4))
    r3=lift(14,mom(baseH+[x],HH,6,1,3))
    r2=lift(14,mom(baseH+[x],HH,6,1,2))
    alpha,beta=6/(1-u),12/(1-u)**2
    W=minus(add(r2,sc(r4,beta)),sc(r3,alpha))
    for f,g in zip(W,baseout[1]+[Z]*4,strict=True):ck(f-g)
    f14=act(A,q5,p6,x);F,V=v.engine(f14)
    C=[[row[j]-row[-1]/q5[-1]*q5[j]for j in (11,12)]for row in (r4,r3)]
    E=[[],[]];M11=[]
    for j in HI:
        n,tr=v.T[j];M11.append(F(tr)[:11])
        es=[v.beta(n-1,m+1)-v.ev(w,V(tr))/n for w,m in ((r4,4),(r3,3))]
        if n<=5:
            for q in es:ck(q)
            ep=[Z,Z]
        else:ep=sl(C,es)
        for U,e0 in zip(E,ep):U.append(e0)
    for i,v0 in zip((11,12),E):A[i]=add(A[i],sl(M11,v0)+[Z]*(i-11))
    A14=act(A,q5,p6,x)
    q4,Hy=add_calc(A14,4,y,r4,q5,HH)
    r3b,Hy3=add_calc(A14,3,y,r3,r4,HH);ck(Hy-Hy3)
    r2b,Hy2=add_calc(A14,2,y,r2,r3,HH);ck(Hy-Hy2)
    th3=r3b[-1]/q4[-1];th2=r2b[-1]/q4[-1];ck(th3-lam)
    w=minus(r4,sc(q5,th3));ck(w[-1]);w=w[:-1]
    drv=minus(r3,sc(r4,th3));gain=drv[-1]/nz(q5[-1]);nz(gain)
    base=minus(drv[:-1],sc(q5[:-1],gain))
    p6good=sc(minus(w,conj(A,base)),O/gain)
    A14=act(A,q5,p6good,x);A15=act(A14,q4,q5,y)
    for ra,m,K,AB in ((q5,5,7,A14),(r4,4,7,A14),(r3,3,7,A14),(r2,2,7,A14),(q4,4,8,A15),(r3b,3,8,A15)):
        for e in scores(AB,ra,m,K).values():ck(e)
    rd=scores(A15,r2b,2,8)
    if diag:
        j=max(rd,key=lambda j:abs(mid(rd[j])))
        print('new three-exception widths 14 refs q2..q5 through7, width15 q4/q3 through8; r2_15 maximal',j,rd[j].str(16),'nonzero',len([ee for ee in rd.values()if 0 not in ee]))
        print('lambda2',th2.str(15),'alpha lambda-beta',(alpha*th3-beta).str(15))
    return A15,q4,r3b,r2b,HH+[Hy],lam,th2,A,p6good,rd
