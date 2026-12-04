from pathlib import Path
from os import environ
from hashlib import sha256
from functools import cache
from math import prod
import importlib.util
from flint import fmpq as Q,fmpq_mat as QM,fmpq_poly as PP
src=Path(environ.get('RK_RESEARCH_DIR','/tmp/rk-moving/ai-generated/research'))/'erk12-early-live-e-two-mode-inlet'/'verify.py'
assert sha256(src.read_bytes()).hexdigest()=='0abf16f1bf2431008329b7adb77d30af5e9d82f69b4dad4be9f336a4c4edfd42'
sp=importlib.util.spec_from_file_location('old_exact',src)
P=importlib.util.module_from_spec(sp)
sp.loader.exec_module(P);P.A=Q
Z=Q(0);O=Q(1)
def lin(a,b):return [u+v for u,v in zip(a,b,strict=True)]
def scale(a,x):return [x*u for u in a]
def diff(a,b):return [u-v for u,v in zip(a,b,strict=True)]
def idx(M,n):return M[:n]
def col_as_arr(M):return [M[i,0]for i in range(M.nrows())]
def fun(q,m):return P.fun(q,m)
def add(M,q,p):
    return M+[scale(diff(p,P.adj(M,q[:-1])),1/q[-1])]
def deriv(a,x):return P.val([k*v for k,v in enumerate(a) if k],x)
def trow(n,w,r,H):
    d=P.LL(w)*P.KK(r,w)-P.LL(r)*P.KK(w,w)
    b0= -H; b1=Q(0)
    T0=(P.KK(r,w)*b0-P.LL(r)*b1)/d
    T1=(P.LL(w)*b1-P.KK(w,w)*b0)/d
    kw=P.pad([deriv(v,w)for v in P.tape(w)],n);kw[6]-=1
    kr=P.pad([deriv(v,r)for v in P.tape(w)],n);kr[7]-=1
    return [-T0*v-T1*u for v,u in zip(kw,kr,strict=True)]
def fit_row(M,x,w,r,H):
    d=P.LL(w)*P.KK(r,w)-P.LL(r)*P.KK(w,w)
    b0=P.L(x)-H; b1=P.K(x,w)
    T0=(P.KK(r,w)*b0-P.LL(r)*b1)/d
    T1=(P.LL(w)*b1-P.KK(w,w)*b0)/d
    return P.grow(M,x,w,[(6,w,T0),(7,r,T1)])
def pooled(n,ii,a,W):
    q=P.lift(n,ii,a[:-1])
    for j,t in zip((3,4,10,11),W):q[j]=a[-1]*t
    return q
def step(M,r,s,k,x):
    q=[((1-x)*u-(k+1)*v)/(c-x)for c,u,v in zip(P.clocks(M),r,s,strict=True)]
    return q+[P.beta(0,k)-sum(q,Z)]
def grow_layers(k):
    while len(P.layers)<k:P.layers.append({v for u in P.layers[-1]for v in P.graft(u)})
E=(Q(2,3),Q(1,3)); W=(Q(5,9),Q(5,9),Q(-1,9)); TH=(Z,Z,Z,-O,Q(3),Z,Z,Z,Z,Z,Q(-3),O)
def construct(h,w,r,a,eta=Q(1,10),x=Q(37,100),y=Q(83,100)):
    e=2*h;z=h*w
    U=P.nodes([Z,z,r,a,e])
    b=fun([Z]+U,4)/fun(U,4)
    c=[Z,z,r,a,b,e]
    w4,w5,w6=(P.rule(c,m)for m in (4,5,6))
    assert len(set(c))==6 and all(s not in c for s in (x,y))
    R=P.nodes(c);assert fun(R,4)==0
    A7=P.grow(P.old6(w),w,w,[])
    r0=r/h
    A8=P.grow(A7,r0,w,[(6,w,P.K(r0,w)/P.KK(w,w))])
    Hv0=[Z,P.L(w),P.L(r0)-Q(5,16)*P.K(r0,w),Z,Z,Q(1,3)]
    mat=QM([[v[3],v[4]]for v in (w4,w5)])
    H=col_as_arr(mat.solve(QM([[-P.dot(v,Hv0)]for v in (w4,w5)])))
    A9=fit_row(A8,a/h,w,r0,H[0]);A10raw=fit_row(A9,b/h,w,r0,H[1])
    A10=[scale(v,h)for v in A10raw]
    Ii=[0,6,7,8,9]
    q4E,q5E=[pooled(10,Ii,v,E)for v in (w4,w5)]
    for q,m in ((q4E,4),(q5E,5)):
        assert P.check(A10,q,m,6)==P.unscaled(A10,q,m,6)==37
    q4W=pooled(11,Ii,w4,W)
    A11=add(A10,q4W,q5E)
    assert sum(A11[-1],Z)==e
    assert P.check(A11,q4W,4,7)==P.unscaled(A11,q4W,4,7)==85
    a12=[-2*v+3*u+t for v,u,t in zip(P.pad(A11[3],11),P.pad(A11[4],11),scale(trow(11,w,r0,eta),h),strict=True)]
    A12=A11+[a12]
    assert sum(a12,Z)==e
    FF,UV=P.engine(A12)
    ep=lambda t:2*FF(t)[3]+FF(t)[4]-3*e**(P.size(t)-1)
    f=((),)*4
    assert ep((f,))!=0 and P.dot(TH,FF((f,)))==eta*ep((f,))
    assert all(P.dot(TH,FF(t))==0 for C in P.layers[:5]for t in C)
    assert all(P.dot(TH,FF(t))==eta*ep(t)for t in P.layers[5])
    r6w=pooled(12,Ii,w6,W)
    coeff=(P.dot(r6w,FF((f,)))-P.beta(5,6))/(eta*ep((f,)))
    assert coeff!=0
    r6=diff(r6w,scale(TH,coeff))
    assert P.check(A12,r6,6,6)==P.unscaled(A12,r6,6,6)==37
    q5=step(A12,pooled(12,Ii,w5,W),r6,5,x)
    A13=add(A12,q5,r6)
    assert sum(A13[-1],Z)==x
    assert P.check(A13,q5,5,7)==P.unscaled(A13,q5,5,7)==85
    q4=step(A13,P.pad(q4W,13),q5,4,y)
    A14=add(A13,q4,q5)
    assert sum(A14[-1],Z)==y
    grow_layers(8)
    assert P.check(A14,q4,4,8)==P.unscaled(A14,q4,4,8)==200
    print('active clocks through initial bank',*[str(v)for v in c],'H correction not Jacobi',str(coeff))
    print('raw group width14 4th Beta true through8, masses',*[round(float(v),9)for v in [q4W[-1],q5[-1],q4[-1]]])
    return A10,A11,A12,A13,A14,q4W,r6,q5,q4,b,coeff
def rank_check(M,k,m):
    grow_layers(k)
    F,_=P.engine(M)
    f=[F(t)for S in P.layers[:k]for t in sorted(S)]
    out=[z+[P.beta(j,m)]for j,S in enumerate(P.layers[:k])for t,z in ((t,F(t))for t in sorted(S))]
    return QM(f).rank(),QM(out).rank()


def linsols(H,tar):
    m,n=H.nrows(),H.ncols()
    U,j=QM([[H[i,t]for t in range(n)]+[tar[i]]for i in range(m)]).rref()
    V=[Z]*n; piv=[]
    for i in range(j):
        p=next(k for k in range(n+1)if U[i,k]!=0)
        if p==n:return None,[]
        piv.append(p);V[p]=U[i,n]
    K=[]
    for j in range(n):
        if j in piv:continue
        u=[Z]*n;u[j]=O
        for i,p in enumerate(piv):u[p]=-U[i,j]
        K.append(u)
    return V,K
def padd(a,b):return lin(P.pad(a,max(len(a),len(b))),P.pad(b,max(len(a),len(b))))
def Xp(a,n=1):return [Z]*n+a
def Gbase(S,H):
    out=[Z]*4
    for j,x in enumerate(S):
        p=P.nodes(S[:j]+S[j+1:]);out=lin(out,scale(p,H[j]/P.val(p,x)))
    return out
def square_model(h,w,r,a):
    e=2*h;z=h*w;r0=r/h
    S=[Z,z,r,e];H=[Z,P.L(w),P.L(r0)-Q(5,16)*P.K(r0,w),Q(1,3)]
    p4=P.nodes(S);gb=Gbase(S,H)
    b0=padd(Xp(gb),scale(gb,-e))
    mats=[[(fun(Xp(p4),5) if j==0 else fun(p4,5) if j==1 else Z)for j in range(5)]]
    for m in (3,4,5):
        mats.append([fun(Xp(p4,2),m)-e*fun(Xp(p4),m),fun(Xp(p4),m)-e*fun(p4,m),
                    fun(Xp(p4,2),m),fun(Xp(p4),m),fun(p4,m)])
    mats.append([Z,Z,a*a,a,O])
    rhs=[-fun(gb,5)]+[-fun(b0,m)for m in (3,4,5)]+[Z]
    ll,mu,k,c1,c0=col_as_arr(QM(mats).solve(QM([[v]for v in rhs])))
    b=-c1/k-a
    G=padd(gb,P.mul(p4,[mu,ll]))
    F=padd(padd(Xp(G),scale(G,-e)),P.mul(p4,[c0,c1,k]))
    R6=P.nodes(S+[a,b])
    assert k!=0 and k*fun(R6,5)==6*fun(G,6)
    assert fun(G,5)==0 and all(fun(F,m)==0 for m in (3,4,5))
    return e,z,b,G,F
def calc(h,w,r,a,x,y,ep2=Q(1,30),ep3=Q(1,7)):
    e,z,b,G,B0=square_model(h,w,r,a)
    c=[Z,z,r,a,b,e]

    P6=P.nodes(c)
    Vb=P.nodes([Z,z,r,a,e]);Ve=P.nodes([Z,z,r,a,b])
    w3=fun(P6,3)/fun(P6,5);w4=fun(P6,4)/fun(P6,5)
    j3=fun(Vb,4)-w3*fun(Vb,6);j4=fun(Vb,5)-w4*fun(Vb,6)
    e3=fun(Ve,3)-w3*fun(Ve,5);e4=fun(Ve,4)-w4*fun(Ve,5)
    ep2=9*P.val(Ve,e)*(fun(G,3)*j4-fun(G,4)*j3)/(e3*j4-e4*j3)
    ep3=3*ep2+Q(1,7)
    print('raw compensation amplitudes ',float(ep2),float(ep3))
    assert len(set(c+[x,y]))==8
    assert all(s!=1 for s in c+[x,y])
    assert fun(P.nodes(c),4)!=0 and fun(G,6)!=0
    hh=P.val(G,a),P.val(G,b)
    A7=P.grow(P.old6(w),w,w,[]);r0=r/h
    A8=P.grow(A7,r0,w,[(6,w,P.K(r0,w)/P.KK(w,w))])
    A9=fit_row(A8,a/h,w,r0,hh[0]);A10=[scale(v,h)for v in fit_row(A9,b/h,w,r0,hh[1])]
    W0=[p for p in W]+[Z]
    eta=ep3-3*ep2
    TH4=[-O,Q(3),Q(-3),O]
    W1=diff(W0,scale(TH4,W0[2]*ep2/eta))
    Def=[]
    for j,ek in ((2,ep2),(3,ep3)):
        Def.append([(1-j)*v+j*u+t for v,u,t in zip(P.pad(A10[3],8+j),P.pad(A10[4],8+j),scale(trow(8+j,w,r0,ek),h),strict=True)])
    A12=A10+Def
    Ii=[0,6,7,8,9];r5=pooled(12,Ii,P.rule(c,5),W1)
    r6=diff(pooled(12,Ii,P.rule(c,6),W1),scale(TH,fun(G,6)/eta))
    assert P.check(A12,r5,5,6)==P.check(A12,r6,6,6)==37
    q5=step(A12,r5,r6,5,x);A13=add(A12,q5,r6)
    assert P.check(A13,q5,5,7)==85
    # Unique scalar degree-six rule for beta4 on the seven pooled sites.
    qs=P.rule(c+[x],4)
    p4=pooled(13,Ii,qs[:-1],W1);p4[-1]=qs[-1]
    f=((),)*4;U=P.engine(A13)[1](f)
    ee=2*U[3]+U[4]-3*e**5
    H13=[(r-c0**5)/ee for r,c0 in zip(U,P.clocks(A13),strict=True)]
    Wt=P.pad(list(TH),13)
    p4=diff(p4,scale(Wt,P.dot(p4,H13)/eta))
    q4=step(A13,p4,q5,4,y);A14=add(A13,q4,q5)
    grow_layers(8);F,U=P.engine(A14)
    cs=P.clocks(A14)
    H=[(d-u**5)/ee for d,u in zip(U(f),cs,strict=True)]
    def check_B(J):
        assert all((cs[i]-e)*H[i]==P.val(B0,cs[i])for i in J)
    idxs=[0,6,7,8,9,12,13];check_B(idxs)
    pool=[P.lift(14,[i],[O])for i in idxs]+[P.lift(14,[3,4,10,11],W1),P.pad(list(TH),14)]
    features=lambda q:[P.dot(q,[x**k for x in cs])for k in range(7)]+[P.dot(q,H),P.dot(q,[x*y for x,y in zip(cs,H,strict=True)])]
    r3head,r3ker=linsols(QM([features(q)for q in pool]).transpose(),[P.beta(k,3)for k in range(7)]+[Z,Z])
    assert r3head is not None and len(r3ker)==1
    r3row=lambda a:[sum(w*v[i]for w,v in zip(a,pool,strict=True))for i in range(14)]
    rows6=[t for S in P.layers[:6]for t in sorted(S)]
    rows5=[t for S in P.layers[:5]for t in sorted(S)]
    # Two independently controlled true grade-six primitive reads.
    Ra=[p4[j]-p4[12]*q5[j]/q5[12]for j in (10,11)]
    def high3(q):
        Cb=[q[j]-q[12]*q5[j]/q5[12]-q[13]*(q4[j]-q4[12]*q5[j]/q5[12])/q4[13]for j in (10,11)]
        d3=[P.beta(P.size(t)-1,4)-P.dot(P.adj(A14,q),F(t))for t in rows6]
        return Cb,d3
    d4=[P.beta(P.size(t)-1,5)-P.dot(P.adj(A13,p4),F(t)[:13])for t in rows6]
    r30=r3row(r3head);r31=r3row(lin(r3head,r3ker[0]))
    C0,d0=high3(r30);C1,d1=high3(r31)

    # All permissible row changes are represented by true through-five kernels.
    from itertools import permutations
    def permute(A,S):
        x=[]
        for i,j in enumerate(S):
            z=[A[j][s] if s<j else Z for s in S]
            assert all(v==0 for v in z[i:]),(S,i,z)
            x.append(z[:i])
        return x
    for perm in ((10,8,9),(8,10,9),(8,9,10)):
        for tail in [(11,),()]:
            if not tail:continue
            S=list(range(8))+list(perm)+[11,12,13]
            Anew=permute(A14,S)
            ps,hs,fs=[ [q[j]for j in S[:len(q)]] for q in (p4,q5,q4)]
            Fnew,_=P.engine(Anew)
            gl=[]
            for j in range(8,12):
                M5=QM([Fnew(t)[:j]for t in rows5])
                tmp,ker=linsols(M5,[Z]*len(rows5))
                for v in ker:
                    t=[P.dot(v,Fnew(t)[:j])for t in rows6]
                    if any(t):gl.append((j,v,t))
            for lam in (Z,O,-O,Q(1,2),Q(-1,2),Q(1,100),Q(1,1000),Q(-1,1000)):
                rawq=r3row(lin(r3head,scale(r3ker[0],lam)))
                rr3=[rawq[j]for j in S]
                bb,res=high3(rawq)
                aa=[ps[j]-ps[12]*hs[j]/hs[12]for j in range(12)]
                bb=[rr3[j]-rr3[12]*hs[j]/hs[12]-rr3[13]*(fs[j]-fs[12]*hs[j]/hs[12])/fs[13]for j in range(12)]
                mat=QM([scale(v,aa[j])+scale(v,bb[j]) for j,w,v in gl]).transpose()
                coeff,_=linsols(mat,d4+res)
                if not coeff:continue
                N=Anew[:12]
                for k,(j,w,v) in zip(coeff,gl,strict=True):
                    N[j]=lin(N[j],scale(w,k))
                M13=add(N,hs,[r6[j]for j in S[:12]])
                M14=add(M13,fs,hs)
                assert P.check(M13,ps,4,7)==P.unscaled(M13,ps,4,7)==85
                assert P.check(M13,hs,5,7)==P.unscaled(M13,hs,5,7)==85
                assert P.check(M14,fs,4,8)==P.unscaled(M14,fs,4,8)==200
                assert P.check(M14,rr3,3,7)==P.unscaled(M14,rr3,3,7)==85
                print('new permuted causal raw-stage chart:',perm,'b',float(b),'param',float(lam),'tap rank',mat.rank())
                raws=tuple(S.index(j)for j in (3,4,10,11))
                return M14,rr3,fs,P.pad(hs,14),W1,raws
            print('permutation blocked',perm,'real high rank',mat.rank(),'aug',QM([r+[p]for r,p in zip(mat.tolist(),d4+res,strict=True)]).rank())
    return None

if __name__=='__main__':
    for a in (Q(3,5),Q(13,20),Q(7,10),Q(7,20),Q(1,2)):
        try: ans=calc(Q(1,5),Q(3,2),Q(1,4),a,Q(37,100),Q(83,100))
        except (AssertionError,ZeroDivisionError) as ex:print('miss',a,ex);continue
        if ans:
            A14,r3,q4,q5,W1,raw=ans
            def shape(q):
                m=sum(q[i]for i in raw)
                return m,q[raw[-1]]-m*W1[-1]
            t0,t1=shape(r3);u0,u1=shape(q4);v0,v1=shape(q5)
            jm=QM([[t0,-4*u0],[t1,-4*u1]])
            if jm.det()==0:print('new raw cancellation dependent');continue
            p,s=col_as_arr(jm.solve(QM([[-20*v0],[-20*v1]])))

            ex=Q(2,5)
            assert (1-ex)**2-s*(1-ex)+p==0
            ey=1-(s-(1-ex))
            C=P.clocks(A14)
            assert ey not in C and ey!=ex and ey!=1
            s2=lin(lin(scale(r3,(1-ex)*(1-ey)),scale(q4,-4*(2-ex-ey))),scale(q5,20))
            assert all(s2[j]==0 for j in raw)
            a0=[z/((c-ex)*(c-ey)) if i not in raw else Z for i,(z,c) in enumerate(zip(s2,C,strict=True))]
            m0=P.beta(0,3)-sum(a0,Z);m1=P.beta(1,3)-P.dot(a0,C)
            ny=(m1-ex*m0)/(ey-ex);nx=m0-ny
            q3=a0+[nx,ny]
            s1=[z*(c-ey)for z,c in zip(q3[:-1],C+[ex],strict=True)]
            A15=add(A14,s1,lin(scale(q4,1-ey),scale(q5,-4)))
            assert sum(A15[-1],Z)==ex
            A16=add(A15,q3,P.pad(q4,15))
            assert sum(A16[-1],Z)==ey
            grow_layers(10)
            assert P.check(A16,q3,3,9)==P.unscaled(A16,q3,3,9)==486
            assert all(q3[i]==0 for i in raw)
            q2=[3*v/(1-c)for v,c in zip(q3,P.clocks(A16),strict=True)]
            q2+=[P.beta(0,2)-sum(q2,Z)]
            A17=add(A16,q2,q3)
            assert sum(A17[-1],Z)==1
            assert P.check(A17,q2,2,10)==P.unscaled(A17,q2,2,10)==1205
            print('rational quartet 17 through10 Beta2 true; new clocks',ex,ey,'new masses',*[float(q)for q in (nx,ny,q2[-1])])
            break
