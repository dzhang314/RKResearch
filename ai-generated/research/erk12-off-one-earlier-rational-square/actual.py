"""Original rooted replay of the strict width-twenty earlier-square tableau."""
from square_certify import *

def build(P):
    tail,scalar,nn=mesh(P)
    x,y,e,d0,d1,F,H=[P[k]for k in ('x','y','e','b','d1','F','H')]
    z,o=I(0),I(1)
    A=[[I(QF(t))*e for t in row.split()]for row in rows]
    BB=[I(QF(t))*e for t in weights.split()]
    O6=shape(A,T6)
    assert all(contains0(dot(BB,w)-e**size(t)/size(t))for t,w in O6.items())
    def sol(D,b,r):
        ans,pp=solve_rect(list(D.values()),b,r)
        assert all(I.box(t).sign()for t in pp)
        assert all(contains0(dot(ans,u)-v)for u,v in zip(D.values(),b,strict=True))
        return ans
    A.append(sol(shape(A,T4),[x**size(t)/size(t)for t in T4],6))
    eta=[(dot(A[7],O6[t])-x**size(t)/size(t))/H(x)for t in T5]
    O5=shape(A,T5)
    A.append(sol(O5,[y**size(t)/size(t)+v*H(y)for t,v in zip(T5,eta,strict=True)],8))
    assert A[8][7].sign()and any(a.sign()for a in eta)
    f5=shape(A,T5)
    powers=[sol(f5,[I(QF(1,j))if size(t)==j else z for t in T5],9)for j in range(1,6)]
    powers.append(sol(f5,eta,9))
    def base(r):return [sum(v*r**(j+1)for j,v in enumerate(p[:5]))+p[-1]*H(r)for p in zip(*powers,strict=True)]
    assert all(contains0(v-(A[7][j]if j<7 else z))for j,v in enumerate(base(x)))
    assert all(contains0(v-(A[8][j]if j<8 else z))for j,v in enumerate(base(y)))
    assert all(contains0(v-(BB[j]if j<7 else z))for j,v in enumerate(base(e)))
    A.append([*BB,z,z])
    for r in (d0,d1):A.append(base(r)+[z]*(len(A)-9))
    V5=shape(A,T5);V6=shape(A,T6)
    _,pp=solve_rect(list(V6.values()),[z]*len(V6),12)
    assert all(I.box(t).sign()for t in pp)
    taps=[]
    for k in (9,10,11):
        t=sol(f5,[-u[k]for u in V5.values()],9)+[z]*(k-9)+[o]
        assert all(contains0(dot(t,v[:k+1]))for v in V5.values())
        assert any(dot(t,v[:k+1]).sign()for v in V6.values())
        taps.append(t)
    def row(r,i):
        aa=base(r)+[z]*(i-9)
        for k,R,t in zip((9,10,11),P['RR'],taps,strict=True):
            v=ev(R,r)/ev(F,r)
            if k>=i:
                assert contains0(v)
                continue
            aa=[a+v*b for a,b in zip(aa,t+[z]*(i-len(t)),strict=True)]
        return aa
    A[10]=row(d0,10);A[11]=row(d1,11)
    for r in tail:A.append(row(r,len(A)))
    assert len(A)==20 and all(len(w)==i for i,w in enumerate(A))
    c=[sum(w,z)for w in A[:7]]+[x,y,e,d0,d1,*tail]
    assert all(contains0(sum(w,z)-q)for w,q in zip(A,c,strict=True))
    b=scalar[:1]+[z]*6+scalar[1:]
    eff=[0,*range(7,20)]
    nu=[ev(F,q)/ev(deriv(nn),q)if j in eff else z for j,q in enumerate(c)]
    assert all(nu[j].sign()for j in eff)
    assert (b[-1]*(1-c[-1])).sign()
    g6=shape(A[:12],T6)
    for r in [e,*P['rr']]:
        seat=row(r,12)
        assert all(contains0(dot(seat,v)-r**size(t)/size(t))for t,v in g6.items())
    print('Actual old bank and first12 rank12; all 185 real virtual B6 rooted inputs.',flush=True)
    return A,c,b,nu

def full(T):
    A,c,b,nu=T;z,o=I(0),I(1)
    Q=[]
    for j in range(6):
        rx=[u*r**j for u,r in zip(b,c,strict=True)]
        U=lambda t:(1-t**(j+1))/(j+1)
        Q.append([u-w*U(r)for u,w,r in zip(out(A,rx),b,c,strict=True)])
    cnt=[0]*5;D={};ranks=[];bad=None;fails=0
    for t in families(12):
        k=n(t)
        v=[prod((D[u][i]for u in t),start=o)for i in range(20)]
        if k<=6:
            assert all(contains0(dot(q,v))for q in Q);cnt[0]+=1
        if k<=11:
            assert contains0(dot(nu,v));cnt[1]+=1
            if k<=7 or all(not a for a in t):ranks.append(v)
        r=dot(b,v)-I(QF(1,k))
        if k<=7:assert contains0(r);cnt[2]+=1
        if all(n(a)<=6 for a in t):assert contains0(r);cnt[3]+=1
        if k==8 and r.sign()and bad is None:bad=t,r
        if r.sign():fails+=1
        if k<=11:D[t]=[k*dot(w,v[:i])for i,w in enumerate(A)]
        cnt[4]+=1
    assert cnt==[37,3047,85,1653,7813] and bad
    _,piv=solve_rect(ranks,[I(0)]*len(ranks),19)
    assert all(I.box(q).sign()for q in piv)
    print('Original V11 rank 19, ordinary six V6 adjoints, size7 order, maxchild<=6 through12:',cnt,flush=True)
    print('Oriented first independent original size8 failure',bad[0],bad[1].show(),flush=True)

if __name__=='__main__':
    P=verify()
    T=build(P)
    full(T)
