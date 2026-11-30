"""Exact inverse early ingress with a quadratic grade-six gauge."""
from pathlib import Path
import sys
r=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(r/'erk12-off-one-earlier-rational-square'))
from square_certify import I,QF,ev,dot,cross,det,deriv,nod,mul,add,xy,pdiv,ibro,contains0,solve_rect,shape,size,rows,weights,T4,T5,T6

Q=QF
int0=lambda f:[0]+[a/Q(j+1) for j,a in enumerate(f)]
lin=lambda pols,w:[sum(a*b for a,b in zip(cs,w,strict=True))for cs in zip(*pols,strict=True)]
def exact_solve(rows,rhs,rank):
    rows=[[Q(v)for v in r]+[Q(k)] for r,k in zip(rows,rhs,strict=True)]
    cols=[]; pivs=[]; width=len(rows[0])-1
    for j in range(width):
        k=len(cols)
        p=max(range(k,len(rows)),key=lambda i:abs(rows[i][j]))
        if not rows[p][j]:continue
        rows[k],rows[p]=rows[p],rows[k]
        pv=rows[k][j];pivs.append(pv);cols.append(j)
        rows[k]=[a/pv for a in rows[k]]
        for i in range(k+1,len(rows)):
            m=rows[i][j]
            if m:rows[i]=[a-m*b for a,b in zip(rows[i],rows[k],strict=True)]
        if len(cols)==rank:break
    assert len(cols)==rank
    X=[Q(0)]*width
    for k,j in reversed(list(enumerate(cols))):
        X[j]=rows[k][-1]-dot(rows[k][:-1],X)
    return X,pivs

def regular(args=None):
    x,y,d,u,e=map(Q,(args or ('7/20','7/10','19/20','1/10','1/2')))
    assert len(set([0,1,x,y,d,u,1/e]))==7
    R=nod([Q(0),Q(0),Q(1)])
    U=xy(mul(R,[21,-59,36]),Q(1,180)); V=xy(mul(R,[0,-2,3]),Q(1,90))
    L=add(xy(U,ev(deriv(V),x)),xy(V,-ev(deriv(U),x)))
    assert ev(L,x) and ev(L,y)
    rho=ev(L,y)/ev(L,x)
    Rs=[([0]*j+R+[0]*(3-j))for j in range(4)]
    G=[ev(deriv(a),y)-rho*ev(deriv(a),x)for a in Rs]
    m=max(range(4),key=lambda j:abs(G[j]));assert G[m]
    Ps=[add(a,xy(Rs[m],-G[j]/G[m]))for j,a in enumerate(Rs)if j!=m]
    assert all(ev(p,0)==ev(p,1)==ev(deriv(p),0)==0 and ev(deriv(p),y)==rho*ev(deriv(p),x)for p in Ps)
    Ls=[]
    for j,z in enumerate((x,y,d)):
        l=nod([v for i,v in enumerate((x,y,d))if i!=j]);Ls.append(xy(l,1/ev(l,z)))
    P=lambda a:[ev(p,a)for p in Ps]
    D=lambda a:[ev(deriv(p),a)for p in Ps]
    ay=[ev(Ls[0],u)*a+ev(Ls[1],u)*b/rho for a,b in zip(P(x),P(y),strict=True)]
    ad=xy(P(d),ev(Ls[2],u))
    K=[det([P(u),ad,D(d)]),det([P(u),ay,D(d)])-det([P(u),ad,D(x)]),-det([P(u),ay,D(x)])]
    assert K[0] and K[2] and K[1]**2-4*K[0]*K[2]>0
    w=ibro(K,Q('929/10000'),Q('930/10000'),230)
    assert w.sign() and ev(deriv(K),w).sign()
    Wd=add(D(d),xy(D(x),-w));Au=add(ay,xy(ad,1/w))
    ca=cross(Au,Wd);cu=cross(P(u),Wd)
    pi=next(j for j,a in enumerate(ca)if I.box(a).sign())
    s=cu[pi]/ca[pi]
    assert s.sign() and all(contains0(v-s*a)for v,a in zip(cu,ca,strict=True))
    Wu=add(D(u),xy(D(x),-s));v=cross(Wd,Wu)
    assert any(a.sign()for a in v)
    B=lin(Ps,v)
    a=[sum(l[j]*ev(B,t)/u for l,t,u in zip(Ls,[x,y,d],[1,rho,w],strict=True)) for j in range(3)]
    # Monic orthogonal polynomials for the positive x dx measure.
    def h(j):
        mat=[[Q(1,2+t+k)for k in range(j)]for t in range(j)]
        v,pp=exact_solve(mat,[-Q(1,2+j+t)for t in range(j)],j)
        assert all(pp)
        return [Q(0),*v,Q(1)]
    h5,h6=h(5),h(6)
    assert all(sum(t/Q(j+k+1)for k,t in enumerate(p))==0 for p in [h5,h6]for j in range(5))
    points=[e*z for z in (x,y,d,u)];qs=[1,rho,w,s]
    M=[[I(1),I(z),I(z*z),-ev(h5,z)/q]for z,q in zip(points,qs,strict=True)]
    fv,piv=solve_rect(M,[I.box(ev(h6,z)/q)for z,q in zip(points,qs,strict=True)],4)
    assert all(I.box(t).sign()for t in piv)
    F=fv[:3];H0=add(h6,xy(h5,fv[-1]));H=lambda c:ev(H0,c)/ev(F,c)
    assert F[-1].sign() and (F[1]*F[1]-4*F[0]*F[2]).sign()==-1
    assert all(contains0(H(I(p))-q)for p,q in zip(points,qs,strict=True))
    def comp_e(p):return [a*e**j for j,a in enumerate(p)]
    pol=add(mul(comp_e(F),B),xy(mul(comp_e(H0),a),-1))
    Q4,rem=pdiv(pol,nod([I(0),I(x),I(y),I(d),I(u)]))
    assert all(contains0(v)for v in rem)
    k=ibro(Q4,Q('5374/10000'),Q('5375/10000'),193)
    assert ev(deriv(Q4),k).sign() and ev(a,k).sign() and H(e*k).sign()
    Wv=add(D(k),xy(D(x),-H(e*k)))
    assert dot(Wv,v).sign() and contains0(ev(B,k)-H(e*k)*ev(a,k))
    refs=[ibro(H0[1:],Q(l,1000),Q(g,1000),199)for l,g in [(74,75),(234,235),(446,447),(667,668),(854,855),(971,972)]]
    assert len(refs)==6 and all(ev(deriv(H0),p).sign()for p in refs)
    stages=[I(0),*map(I,points),e*k,I(1),I(e)]
    assert all((b-a).sign()for j,a in enumerate([*stages,*refs])for b in [*stages,*refs][:j])
    assert H(I(e)).sign()
    print('Exact sigma, d1 normalized payout, next offmesh receiver, alpha:', w.show(),s.show(),k.show(),fv[-1].show(),flush=True)
    return dict(e=e,x=x,y=y,d=d,u=u,v=k,h=H0,F=F,H=H,refs=refs,rho=rho,L=Ls,clk=stages[:-1],K=K)

def old(P):
    e,x,y,rho=(P[t]for t in ('e','x','y','rho'));x*=e;y*=e
    A=[[Q(t)*e for t in row.split()]for row in rows]
    BB=[Q(t)*e for t in weights.split()]
    G6=shape(A,T6)
    assert all(dot(BB,w)==e**size(t)/size(t)for t,w in G6.items())
    gg=shape(A,T4)
    new,pv=exact_solve(list(gg.values()),[x**size(t)/size(t)for t in gg],6)
    assert all(pv) and all(dot(new,w)==x**size(t)/size(t)for t,w in gg.items())
    A.append(new)
    eta=[dot(A[7],G6[t])-x**size(t)/size(t)for t in T5]
    assert any(a for a,t in zip(eta,T5,strict=True)if size(t)==5)
    G5=shape(A,T5)
    bb=[y**size(t)/size(t)+v*rho for t,v in zip(G5,eta,strict=True)]
    new,pv=exact_solve(list(G5.values()),bb,8)
    assert all(pv) and new[-1] and all(dot(new,r)==b for r,b in zip(G5.values(),bb,strict=True))
    A.append(new)
    G5=shape(A,T5)
    power=[]
    for j in range(1,6):
        b=[Q(1,j)if size(t)==j else Q(0)for t in G5]
        w,ps=exact_solve(list(G5.values()),b,9)
        assert all(ps) and all(dot(w,f)==v for f,v in zip(G5.values(),b,strict=True))
        power.append(w)
    w,ps=exact_solve(list(G5.values()),eta,9)
    assert all(ps) and all(dot(w,f)==v for f,v in zip(G5.values(),eta,strict=True))
    power.append(w)
    return A,power,eta,BB

def physical(P):
    A,dec,eta,BB=old(P);A=[list(map(I,a))for a in A];z=I(0)
    e=P['e'];x,y,d,u,v=P['clk'][1:6];H=P['H'];L=P['L']
    def base(t):
        return [sum(a*t**(j+1)for j,a in enumerate(w[:5]))+w[5]*H(t)for w in zip(*dec,strict=True)]
    assert all(contains0(a-b)for a,b in zip(base(x),A[7]+[z,z],strict=True))
    assert all(contains0(a-b)for a,b in zip(base(y),A[8]+[z],strict=True))
    A.append(base(d))
    G=shape(A,T6)
    def ap_for(t):
        n=size(t)
        lapse=[(w**n/n-dot(A[j],G[t][:j]))/H(w)for j,w in enumerate((x,y,d),7)]
        return [sum(w*a[k]for w,a in zip(lapse,L,strict=True))/e**k for k in range(3)]
    gauges={t:ap_for(t)for t in G}
    assert any(g[2].sign()for g in gauges.values())
    want=lambda t,c:c**size(t)/size(t)-H(c)*ev(gauges[t],c)
    def row(q,A):
        G=shape(A,T6);w=[want(t,q)for t in G];v,ps=solve_rect(list(G.values()),w,len(A))
        assert all(I.box(h).sign()for h in ps) and all(contains0(dot(v,a)-u)for a,u in zip(G.values(),w,strict=True))
        return list(map(I.box,v))
    A.append(row(u,A));A.append(row(v,A));G=shape(A,T6)
    _,ps=solve_rect(list(G.values()),[z]*37,12)
    assert all(I.box(v).sign()for v in ps)
    for c in P['refs']:
        ar=row(c,A)
        assert all(contains0(dot(ar,w)-c**size(t)/size(t))for t,w in G.items())
    print('Literal early V5 rank9; actual V6 ranks 10,11,12; 222 exact original virtual B6 reads; a genuine quadratic size-six response.',flush=True)
    return A,row,gauges

if __name__=='__main__':
    P=regular();physical(P)
