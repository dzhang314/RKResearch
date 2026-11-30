"""Exact real scalar and physical guard circuit for the paired adjoints."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-released-five-fourth-hole'))
from scalar import *
from bound import Fp,ww,families,nsize,pzero,pure
from fractions import Fraction as RF
from places import nmod_poly

def fit(d,ctx,xx,yy,E0,early,tail):
    r=lambda a:ctx(RF(str(a)))
    H=d['R5']; N=d['N']; K=d['K']
    origin,one=r(0),r(1)
    ix=[0,*range(7,11),*range(12,19)]
    c=[sum(r(E)*r(q)for q in row.split())for row in rows]+[xx,yy,*early[:2],E0,*early[2:],*tail]
    assert len(c)==19 and len(ix)==12
    b=[origin]*19;b[0]=d['p0'];b[8]=d['by'];b[11]=d['bE']
    for i in [7,9,10,12,13,*range(14,19)]:
        b[i]=-pol(d['L3'],c[i])/(pol(H,c[i])*pol(diff(N),c[i]))
    pp=[u*(one-v)for u,v in zip(b,c,strict=True)]
    w=lambda i,ls:prod(c[i]-c[j]for j in ls if j!=i)
    n0=[one/w(i,ix)if i in ix else origin for i in range(19)]
    n1=[u*v for u,v in zip(n0,c,strict=True)]
    sig=lambda z:-pol(K,c[-1])+(z-c[-1])/7
    tx=lambda z:(one-z)/2
    bu=lambda z:(one+2*z)/3
    s0=[u*sig(v)for u,v in zip(n0,c,strict=True)]
    L=lambda z:pol(K,z)+sig(z)
    cub=lambda z:c[-1]*L(z)-pol(K,z)*bu(z)
    L3idx=range(16,19)
    pn=lambda z:prod(z-c[i]for i in L3idx)
    s1=[u*(cub(v)+r(2)*K[2]*pn(v)/3)for u,v in zip(n0,c,strict=True)]
    # Later additions are actual chronological rows, supported on preceding
    # effective nodes. Their leading coefficient reads are tested independently.
    d9=[L(c[i])/(pp[-1]*(c[i]-c[-1])*w(i,ix[:-1]))if i in ix[:-1]else origin for i in range(19)]
    d8=[one/w(i,ix[:-3])if i in ix[:-3]else origin for i in range(19)]
    R=[[row[i]for i in L3idx]for row in (s0,pp,[u*v for u,v in zip(pp,c,strict=True)])]
    a,b0,c0=R
    det=a[0]*(b0[1]*c0[2]-b0[2]*c0[1])-a[1]*(b0[0]*c0[2]-b0[2]*c0[0])+a[2]*(b0[0]*c0[1]-b0[1]*c0[0])
    assert det.sign()if ctx is I else det
    a8=sol(R,[origin,origin,r(2)*K[2]/3])
    out=[pp[i]*tx(z)+s0[i]for i,z in enumerate(c)]
    out1=[pp[i]*tx(z)*bu(z)+s1[i]for i,z in enumerate(c)]
    return dict(c=c,b=b,p=pp,nu=n0,nv=n1,S0=s0,S1=s1,low0=out,low1=out1,ix=ix,
                d9=d9,d8=d8,a8=a8,det=det,T1=tx,B1=bu,head=[9,10,11,12,13])

def prepare():
    x,y,Ix,M=orient()
    j4=tpoly(J);j3,rem0=rem(j4,[-y,F(1)]);assert not rem0
    H=[F(0)]+j4
    WR=tpoly(wm(D,lambda p:sum(v/Q((j+1)*(j+2))for j,v in enumerate(co(p)))))
    q0=pol(WR,F(0))/diff(tpoly(D))[0]
    qe=pol(WR,fp(E))/pol(diff(tpoly(D)),fp(E))
    qy=pol(WR,y)/pol(diff(tpoly(D)),y)
    assert q0==Q(1,42)and qe==Q(64,525)
    lc=fp(Q(1,10**10));K=scale(nod([fp(Q(21,50)),fp(Q(67,100))]),lc)
    L2=[lc*Q(1,100000)];L3=mul([-y,F(1)],L2)
    den=mul(mul([-x,F(1)],[F(1),F(-1)]),WR)
    R2=rem(mul([fp(-2*E),F(2)],invmod(den,j3)),j3)[1]
    beta=1+lc*pol(R2,F(1))/pol(j3,F(1))
    C4=plus(mul([-beta,F(1)],j3),scale(R2,lc))
    C3,v=rem(C4,[F(-1),F(1)]);assert not v
    P5=scale(plus(mul(K,j3),scale(mul(mul([F(1),F(-1)],[F(1),F(-1)]),L2),fp(Q(1,2)))),1/lc)
    N=mul(mul(nod([x,y]),C4),P5)
    assert len(C3)==4 and len(P5)==6 and N[-1]==1
    cert=plus(mul(mul(C4,[-x,F(1)]),mul([F(1),F(-1)],WR)), [fp(2*E)*lc,-2*lc])
    assert not rem(cert,j3)[1]
    p0=q0-pol(L3,F(0))/(diff(H)[0]*pol(N,F(0)))
    by=qy/(1-y)-pol(diff(L3),y)/(pol(diff(H),y)*pol(diff(N),y))
    bE=qe/(1-E)
    vI=lambda u:pol([RF(str(u.a[i]))for i in range(12)],Ix)
    vP=lambda p:list(map(vI,p))
    d=dict(m=co(M),x=x,y=y,C4=C4,P5=P5,N=N,R5=H,L3=L3,K=K,p0=p0,by=by,bE=bE,q0=q0)
    dI={k:vP(v)if isinstance(v,list)else vI(v)for k,v in d.items()if k!='m'}
    bb=lambda p,rr:[ibro(vP(p),RF(l),RF(r),130)for l,r in rr]
    cr=[('8/100','9/100'),('73/100','74/100'),('91/100','92/100')]
    pr=[('8/100','9/100'),('41/100','43/100'),('66/100','68/100'),('73/100','74/100'),('91/100','92/100')]
    er=bb(C3,cr)+[I(1)];tr=bb(P5,pr)
    jr=bb(j3,cr)
    yy=dI['y'];xx=dI['x'];ei=I('1/2')
    pts=[I(0),xx,yy,ei,*er,*tr,*jr]
    assert all((z-w).sign()for i,z in enumerate(pts)for w in pts[i+1:])
    assert all(pol(diff(dI['N']),u).sign()for u in [xx,yy,*er,*tr])
    assert all(pol(dI['R5'],u).sign()for u in [xx,*er,*tr])
    assert dI['p0'].sign()and dI['by'].sign()
    raw=fit(dI,I,xx,yy,ei,er,tr)
    assert all(raw['b'][i].sign()for i in [*raw['ix'],11])
    assert all(raw['p'][i].sign()for i in [i for i in raw['ix']if i!=13])
    params=sum([list(u)for u in [er,tr]],[])
    log('Guarded real early and tail clocks:',[u.show()for u in params])
    log('Actual high 3x3 determinant:',raw['det'].show())
    log('Guarded high V8 echo amplitudes:',[a.show()for a in raw['a8']])
    # Exact true V6 rank increase at e. The first eleven have five scalar
    # sites, and the sole model polynomial is a multiple of their nodal.
    AA=[[Q(a)*E for a in row.split()]for row in rows]
    FF=shape(AA,T6);co0=[sum(row)for row in AA]
    DD=s.Matrix([[f[i]-co0[i]**(size(t)-1)for i in range(1,7)]for t,f in FF.items()])
    omega,=DD.nullspace()
    assert sum(a*pe(J,c)*c for a,c in zip(omega,co0[1:],strict=True))==Q(1,88)
    assert len({v for w,v in zip(omega,co0[1:],strict=True)if w})>=2
    O=[I(RF(str(z)))for z in co0[1:]]
    rho=lambda z,vs:prod(z-v for v in vs)
    vs=[I(0),xx,yy,*er[:2]]
    alpha=88*sum(I(RF(str(w)))*rho(c,vs)for w,c in zip(omega,O,strict=True))
    rr=rho(ei,vs)-alpha*pol(dI['R5'],ei)
    assert rr.sign()
    log('True V6 ingress e evaluation on the only prior model kernel:',rr.show())
    # Full 2x2 paid source moments, including the real e source.
    def psi(ls,j):
        v=[I(1)]
        for w in ls:
            r=[I(0)]*(len(v)+1)
            for i,a in enumerate(v):r[i]-=w*a;r[i+1]+=a
            v=r
        return sum(a*(RF(1,(i+j+1)*(i+j+2))-RF(64,525)*RF(1,2)**(i+j))for i,a in enumerate(v))
    bases=([I(0),xx,yy,*er[:1]],vs,vs,[*vs,er[2]])
    for pp in bases:
        m0,m1,m2=[psi(pp,j)for j in range(3)]
        z=m0*m2-m1*m1;assert z.sign()
        log('Exact nonzero early 2x2 paid moment determinant:',z.show())
    # At the final source, the two exact scalar moments coincide, not a
    # numerical near-equality. R2/J3 trace by partial fractions.
    np=nod([F(0),x,y]);np=mul(np,C4)
    assert ell(np)-qe*pol(np,fp(E))==2*lc/pol(j3,F(1))
    assert ell([F(0)]+np)-qe*fp(E)*pol(np,fp(E))==2*lc/pol(j3,F(1))
    return d

def split(d,limit=2):
    scalar_keys=('x','y','C4','P5','N','R5','L3','K','p0','by','bE','q0')
    reps={k:[[RF(str(v.a[i]))for i in range(12)]for v in d[k]]if isinstance(d[k],list)
          else [RF(str(d[k].a[i]))for i in range(12)] for k in scalar_keys}
    cnt=0
    for prime in s.primerange(2000,500000):
        Fp.p=prime
        try:
            f=lambda v:Fp(v).v
            m=nmod_poly([f(a)for a in d['m']],prime)
            for xv,j in m.roots():
                xx=int(xv)
                rr=lambda u:pol(list(map(Fp,u)),Fp(xx))
                H={k:[rr(v)for v in reps[k]]if isinstance(d[k],list)else rr(reps[k])for k in scalar_keys}
                ee=[q for q,j in nmod_poly([v.v for v in H['C4']],prime).roots()]
                tt=[q for q,j in nmod_poly([v.v for v in H['P5']],prime).roots()]
                if len(ee)!=4 or len(tt)!=5 or 1 not in ee:continue
                if len(set(ee+tt+[xx,H['y'].v,0,Fp(E).v]))!=13:continue
                ee=[Fp(int(v))for v in ee if v!=1]+[Fp(1)]
                tt=list(map(lambda z:Fp(int(z)),tt))
                yield H,ee,tt
                cnt+=1
                if cnt>=limit:return
        except ValueError:
            continue
    assert cnt>=limit

def literal(d,er,tr):
    x,y=d['x'],d['y'];e=Fp(E);z=Fp(0);one=Fp(1);H=d['R5']
    cfg=fit(d,Fp,x,y,e,er,tr)
    p,c,b,ix=[cfg[k]for k in ['p','c','b','ix']]
    s0,s1=[cfg[k]for k in ['S0','S1']]
    A=[[Fp(Q(q)*E)for q in row.split()]for row in rows]
    B=[Fp(Q(q)*E)for q in weights.split()]
    G=shape(A,T6)
    assert all(eq(B,G[t])==e**size(t)/size(t)for t in T6)
    A.append(rect([G[t]for t in T4],[x**size(t)/size(t)for t in T4],6,Fp,True))
    G5=shape(A,T5)
    A.append(rect(list(G5.values()),[y**size(t)/size(t)for t in T5],8,Fp,True))
    M=list(shape(A,T5).values())
    eps=[(eq(A[7],G[t])-x**size(t)/size(t))/pol(H,x)for t in T5]
    U=[rect(M,[one/j if size(t)==j else z for t in T5],9,Fp,True)for j in range(1,6)]
    U.append(rect(M,eps,9,Fp,True))
    rr=lambda t:[sum(w*t**(j+1)for j,w in enumerate(u[:5]))+u[5]*pol(H,t)for u in zip(*U,strict=True)]
    pad=lambda a,k:a+[z]*(k-len(a))
    assert rr(x)==pad(A[7],9)and rr(y)==pad(A[8],9)
    for j in range(9,19):A.append(pad(B if j==11 else rr(c[j]),j))
    V5=list(shape(A,T5).values());V6=list(shape(A,T6).values())
    rk=[rank([v[:n]for v in V6])for n in range(10,15)]
    assert rk==[10,11,12,12,12],rk
    cov=[]
    for j in (9,10,11,12,13):
        X0,dd=(V5,9)if j<=11 else (V6,12)
        tap=rect([v[:dd]for v in X0],[-v[j]for v in X0],dd,Fp,True)+[z]*(j-dd)+[one]
        assert all(not eq(tap,v[:j+1])for v in X0)
        cov.append(tap)
    # Pay the two exact adjoints before the high q echo. The low target
    # excludes its known contribution; d9 is physically already attached.
    A[-1]=[a+b for a,b in zip(A[-1],cfg['d9'][:-1],strict=True)]
    assert [sum(row,z)for row in A]==c
    a8=cfg['a8']
    # The target before the real high echo is the post target minus its known contribution.
    L0=cfg['low0']
    L1=[a-Fp(2)*d['K'][2]*v/3 for a,v in zip(cfg['low1'],cfg['d8'],strict=True)]
    C=[a*b for a,b in zip(p,c,strict=True)]
    for j,tap in reversed(list(zip(cfg['head'],cov,strict=True))):
        v=[prod(c[i]-c[k]for k in ix if k<=j)if i in ix and i>j else z for i in range(19)]
        m=[eq(p,[a*b**q for a,b in zip(v,c,strict=True)])for q in range(3)]
        u=[L0[j]-ww(A,p)[j],L1[j]-ww(A,C)[j]]
        if j==13:
            assert m[0]==m[1]and u[0]==u[1]
            a,bb=u[0]/m[0],z
        else:a,bb=sol([m[:2],m[1:]],u)
        for i in range(j+1,19):
            mult=v[i]*(a+bb*c[i])
            if mult:A[i]=[x+mult*w for x,w in zip(A[i],pad(tap,i),strict=True)]
    assert ww(A,p)==L0 and ww(A,C)==L1
    assert [sum(u,z)for u in A]==c
    V9=shape(A,catalog(9))
    assert all(not eq(cfg['d8'],v)for t,v in V9.items()if size(t)<=8)
    assert eq(cfg['d8'],V9[((),)*8])==one
    phi=shape(A,catalog(10))
    assert all(not eq(s0,v)for v in phi.values())
    for i,a in zip(range(16,19),a8,strict=True):
        assert not any(cfg['d8'][i:])
        A[i]=[u+a*w for u,w in zip(A[i],cfg['d8'][:i],strict=True)]
    assert ww(A,p)==cfg['low0']and ww(A,C)==cfg['low1']
    assert [sum(u,z)for u in A]==c
    bt=d['q0'];A.append([(u-v)/bt for u,v in zip(p,ww(A,b),strict=True)])
    b.append(bt);c.append(one);p.append(z);s0.append(z);s1.append(z)
    assert ww(A,b)==p and [sum(u,z)for u in A]==c
    return A,b,p,c,s0,s1

def replay(result):
    A,b,p,c,S0,S1=result
    D={};U={};counts=[0]*6;bad9=None
    for t in families(12):
        n=nsize(t);flat=all(nsize(u)<=5 for u in t)
        if n>10 and not flat:continue
        v=[prod((U[u][i]for u in t),start=Fp(1))for i in range(20)]
        D[t]=v
        if n<=10:assert not eq(S0,v);counts[0]+=1
        if n<=9:assert not eq(S1,v);counts[1]+=1
        pp=eq(p,v);bb=eq(b,v)
        if n<=8:assert pp==pzero(t);counts[2]+=1
        if n<=9:assert bb==Fp(1)/n;counts[3]+=1
        if flat and n<=11:assert pp==pzero(t);counts[4]+=1
        if flat:assert bb==Fp(1)/n;counts[5]+=1
        if n==9 and pp!=pzero(t):bad9=(t,pp-pzero(t))
        if n<=10:U[t]=[n*eq(r,v[:i])for i,r in enumerate(A)]
    assert counts==[1205,486,200,486,572,913]
    assert bad9
    print('Independent full raw exact leaf-graft at',Fp.p,counts,'p9 diagnostic',bad9[1],flush=True)

if __name__=='__main__':
    d=prepare()
    for h,er,tr in split(d):
        print('Split field',Fp.p,'early',*[str(x)for x in er],'tail',*[str(x)for x in tr],flush=True)
        replay(literal(h,er,tr))
