"""Exact actual V7 chronological moment gates for the moved-e degree-seven bank."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(here / "erk12-beta-effective-e-degree-seven"))
from literal7 import *
from physical import mid


def T(j):
    d = (j+1)*(j+2)
    return mul([QF(1),QF(-1)], [QF(k+1,d) for k in range(j+1)])


def moment(f,H):
    """Reference exact on the unique degree-at-most-six remainder."""
    _, f = pdiv(f,H)
    return sum(w / ((j+1)*(j+2)) for j,w in enumerate(f))


def frame(p):
    H = p['H']
    Z = nod([I(0),*(p[k] for k in ('x','y','e','d0','d1'))])
    m = lambda f: moment(f,H)
    return m,Z


def func(m,g,j):
    return m(mul(g,T(j)))


def tighten():
    """Same exact starter branch, with more resolution in its algebraic roots."""
    C=list(map(QF,CENT))
    radius=QF(1,2**220)
    B=[I(c-radius,c+radius)for c in C]
    jet=lambda v:core([AD(z,[int(i==j)for j in range(3)])for i,z in enumerate(v)],AD)
    f0,f1=jet(C),jet(B)
    mag=lambda v:max(abs(v.lo),abs(v.hi))
    M=[[mid(v)for v in f.g]for f in f0]
    determinant=det(M)
    assert determinant
    cols=list(zip(*M,strict=True))
    inverse=[xy(cross(cols[(i+1)%3],cols[(i+2)%3]),1/determinant)for i in range(3)]
    sh=max(mag(dot(row,[f.v for f in f0]))for row in inverse)
    ga=max(sum(mag(int(i==j)-sum(u*v.g[j]for u,v in zip(row,f1,strict=True)))
               for j in range(3))for i,row in enumerate(inverse))
    assert sh<radius/4 and ga<QF(1,4)
    d=core(B,I.box,True)
    i=ibro(d['d1_poly'],QF(89,100),QF(91,100),210)
    assert ev(deriv(d['d1_poly']),i).sign()
    x=actual(d,i)
    assert all(x[k].sign()for k in ('Lx','Ly','Ex','Ez','card1'))
    print('Same original oriented real root, narrowed to radius 2^-220',float(sh/radius),float(ga),flush=True)
    return x


def three_clock_rule(p):
    m,Z=frame(p)
    s,r=I(QF(8,25)),I(QF(19,20))
    G=[Z,mul(Z,[-s,1]),mul(Z,nod([s,r]))]
    rhs=[[func(m,g,j)for j in (0,3)]for g in G]
    v=rhs[-1]
    aa=[m([0]*j+G[-1])for j in range(5)]
    D=aa[0]*v[1]-aa[3]*v[0]
    assert D.sign() and v[0].sign()
    t=(aa[1]*v[1]-aa[4]*v[0])/D
    gs=G+[mul(G[-1],[-t,1])]
    maps=[];piv=[]
    for g,L,y in zip(G,gs[1:],rhs,strict=True):
        if len(maps)==2:
            moment0=m(L)
            assert moment0.sign()
            sol,ps=[y[0]/moment0],[moment0]
        else:
            sol,ps=solve_rect([[m([0]*(j+k)+L)for k in range(2)]for j in (0,3)],y,2)
        R=mul(L,sol)
        assert len(R)<=10
        assert all(contains0(m([0]*j+R)-a)for j,a in zip((0,3),y,strict=True))
        maps.append(R);piv.extend(ps)
    print("Actual V7 payment clocks (s,r,t) and nonzero time gate", [z.show()for z in (s,r,t)],D.show(),flush=True)
    return [s,r,t],G,maps,piv


def quadrature(p,xyz):
    x,y,e,d0,d1,HH=[p[k]for k in ('x','y','e','d0','d1','H')]
    nn=nod([x,y,d0,d1,*xyz])
    ff=P(X*sum(Q(str(v))*X**j for j,v in enumerate(J6)))
    ell=lambda a:sum(v/Q((j+1)*(j+2))for j,v in enumerate(co(a)))
    W=[I(QF(str(v)))for v in co(wm(ff,ell))]
    refs=[bracket(J6,QF(l,100),QF(h,100),250)for l,h in [(6,7),(20,21),(39,40),(79,80),(93,94)]]
    U=[I(0)]*5
    for r in refs:
        pp=nod([v for v in refs if v is not r])
        U=add(U,xy(pp,(1-r)/(ev(nn,r)*ev(W,r)*ev(pp,r))))
    eps=1/U[-1]
    assert eps.sign()
    pp=xy(U,eps)
    tail=[ibro(pp,QF(l,10000),QF(h,10000),208)for l,h in [(758,760),(1732,1735),(6813,6816),(9870,9873)]]
    assert all(ev(deriv(pp),r).sign()for r in tail)
    nn=mul([-e,1],mul(nn,pp))
    L=xy([-e,1],eps)
    bp=lambda r:ev(W,r)/(ev(deriv(HH),r)*(1-r))
    boo=lambda a:-ev(L,a)/(ev(HH,a)*ev(deriv(nn),a))
    b0=bp(I(0))-ev(L,0)/(ev(deriv(HH),0)*ev(nn,0))
    be=bp(e)-eps/(ev(deriv(HH),e)*ev(deriv(nn),e))
    b20=I(QF(str(sum(v/Q(k+1)for k,v in enumerate(co(ff)))/ff.eval(1))))
    assert all(r.sign()for r in (b0,be,b20))
    b=[b0]+[I(0)]*6+[boo(x),boo(y),be,boo(d0),boo(d1),*[boo(r)for r in [*xyz,*tail]],b20]
    cc=[I(0),x,y,e,d0,d1,*xyz,*tail,I(1)]
    tests=[*cc,*refs]
    assert all((r-s).sign()for k,r in enumerate(tests)for s in tests[:k])
    assert all(v.sign()for k,v in enumerate(b)if not 1<=k<=6)
    # Audited reference fit, separate from the continuous order beyond 13.
    idx=[0,*range(7,20)]
    ref=[(bp(r),r)for r in [I(0),e,*refs]]+[(b20,I(1))]
    for j in range(16):
        u=sum(b[i]*r**j for i,r in zip(idx,cc,strict=True))
        assert contains0(u-sum(a*r**j for a,r in ref))
        if j<=13:assert contains0(u-I(QF(1,j+1)))
    print('Real four-atom remesh and nonzero physical masses',
          [w.show()for w in tail],eps.show(),min(abs(float(mid(b[i])))for i in idx),flush=True)
    return tail,b


def attach(p):
    import literal7
    literal7.verify=lambda:p
    literal7.ibro=lambda coefficients,l,h,k:ibro(coefficients,l,h,205)
    A0,c0,_,_,_,_=literal7.build()
    xyz,G,R,pg=three_clock_rule(p)
    s,r,t=xyz
    tail,B=quadrature(p,xyz)
    z,o=I(0),I(1)
    # The nine-site degree-8 interpolation is only a representation of already
    # frozen physical receiver coefficients, never a fit to any order residual.
    k0=[0,7,8,9,10,11,12,13,14]
    coeff=[[z]*9 for _ in range(12)]
    for k in k0:
        L=nod([c0[j]for j in k0 if j!=k]);L=xy(L,1/ev(L,c0[k]))
        for i in range(min(k,12)):
            coeff[i]=add(coeff[i],xy(L,A0[k][i]))
    for k in [0,*range(7,19)]:
        assert all(contains0(ev(f,c0[k])-(A0[k][j]if j<k else z))for j,f in enumerate(coeff))
    c=c0[:12]+xyz+tail+[o]
    A=[list(a)for a in A0[:12]]
    for k in range(12,19):
        A.append([ev(f,c[k])for f in coeff]+[z]*(k-12))
    g6=shape(A,T6);T7=catalog(7)
    tap=[]
    for i in range(12,15):
        q,ps=solve_rect([v[:12]for v in g6.values()],[-v[i]for v in g6.values()],12)
        w=q+[z]*(i-12)+[o]
        assert all(contains0(dot(w,v[:i+1]))for v in g6.values())
        u7=shape(A[:i+1],T7)
        assert any(dot(w,v).sign()for g,v in u7.items()if size(g)==7)
        tap.append(w);pg.extend(ps)
    def res(E,L,k):
        return xy(add(E,xy(L,-1)),1/k)
    F=[None,None,xy(R[2],1/ev(G[2],t))]
    F[1]=res(R[1],xy(F[2],ev(G[1],t)),ev(G[1],r))
    F[0]=res(R[0],add(xy(F[1],ev(G[0],r)),xy(F[2],ev(G[0],t))),ev(G[0],s))
    for i,f in enumerate(F,12):
        assert len(f)<=10 and all(contains0(ev(f,c[k]))for k in [0,*range(7,i+1)])
        for j in range(i+1,19):
            amount=ev(f,c[j]);w=tap[i-12]+[z]*(j-i-1)
            A[j]=[a+amount*b for a,b in zip(A[j],w,strict=True)]
    P0=[a*(1-r)for a,r in zip(B,c,strict=True)]
    A.append([(a-b)/B[-1]for a,b in zip(P0[:-1],out(A,B),strict=True)])
    assert all(contains0(sum(a,z)-r)for a,r in zip(A,c,strict=True))
    assert all(contains0(a-b)for a,b in zip(P0,out(A,B),strict=True))
    k0=[0,*range(7,19)]
    nu=[o/prod(c[i]-c[j]for j in k0 if i!=j)if i in k0 else z for i in range(20)]
    assert nu[9].sign()and all(I.box(v).sign()for v in pg)
    return A,c,B,P0,nu,pg


def census(p,F):
    A,c,B,P0,nu,pg=F
    W=[]
    for j in range(5):
        uu=out(A,[w*r**j for w,r in zip(P0,c,strict=True)])
        W.append([a-w*ev(T(j),r)for a,w,r in zip(uu,P0,c,strict=True)])
    cnt=[0]*7;U={};b10=None;p9=None;sel=[];V7=[]
    wp={}
    for tau in families(12):
        k=n(tau);flat=all(n(y)<=5 for y in tau)
        v=[prod((U[y][i]for y in tau),start=I(1))for i in range(20)]
        b=dot(B,v)-I(QF(1,k));p1=dot(P0,v)-I(QF(1,k*(k+1)))
        if k<=6:
            assert all(contains0(dot(w,v))for w in W)
            cnt[0]+=1
        if k<=7:
            for j in (0,3):assert contains0(dot(W[j],v))
            for j in (1,2,4):
                r=dot(W[j],v)
                if r.sign()and j not in wp:wp[j]=tau,r
            cnt[1]+=1;V7.append(v[:15])
        if k<=10:
            assert contains0(dot(nu,v));cnt[2]+=1
            if k<=7 or all(not a for a in tau)or (k in (9,10)and
               len([a for a in tau if n(a)==5])==1 and all(n(a)in (1,5)for a in tau)):
                sel.append(v[:19])
        if k<=8:
            assert contains0(p1);cnt[3]+=1
        if k<=9:
            assert contains0(b);cnt[4]+=1
        if flat and k<=11:assert contains0(p1)
        if flat:assert contains0(b);cnt[5]+=1
        if k==9 and p1.sign()and p9 is None:p9=tau,p1
        if k==10 and b.sign()and b10 is None:b10=tau,b
        if k<12:U[tau]=[k*dot(row,v[:i])for i,row in enumerate(A)]
        cnt[6]+=1
    assert cnt==[37,85,1205,200,486,913,7813] and p9 and b10 and sorted(wp)==[1,2,4]
    print('Exact actual V7, carrier, p8, b9, flat b12 and full original census:', cnt,flush=True)
    print('Separated original p9/b10 residuals', p9[0],p9[1].show(),b10[0],b10[1].show(),flush=True)
    print('Partial-payment limits on true V7 (W1/W2/W4):',[(j,a,v.show())for j,(a,v)in sorted(wp.items())],flush=True)
    _,pi=solve_rect(sel,[I(0)]*len(sel),18)
    _,pj=solve_rect(V7,[I(0)]*len(V7),15)
    assert all(v.sign()for v in pi+pj)
    print('Actual V7/V10 ranks 15/18, verified original pivot floor', min(abs(float(mid(w)))for w in pi+pj),flush=True)


if __name__=='__main__':
    verify()
    p=tighten()
    census(p,attach(p))
