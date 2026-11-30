"""Four untouched tails and the real d4=1 V7-null donor; two full adjoints."""
from d4 import *
from physical import stepadd

def full_pair():
    A,c,*_=live()
    A=[list(r)for r in A[:12]];c=c[:12]
    d=real_root();ctx=d['w'][0]
    x,y,e,d2,d3,mm,C5,J4,H=c[7],c[8],c[9],d['d2'],d['d3'],d['M'],d['C5'],ctx['j'],ctx['h']
    z=I(0);o=I(1);q0=I(QF(1,42));qe=I(QF(64,525))
    tail=[I(QF(v))for v in ('73/1000','57/200','67/100','94/100')]
    P4=nod(tail);N=mul(nod([x,y]),mul(C5,P4));assert len(N)==12
    pts=[*c[:1],*c[7:],d2,d3,o,*tail]
    assert all((a-b).sign()for i,a in enumerate(pts)for b in pts[:i])
    for q in [x,y,*c[10:],d2,d3,o,*tail]:assert ev(H,q).sign()and ev(deriv(N),q).sign()
    k=mul(P4,mm);k2=mm[2]
    K1=ev(k,o)/ev(J4,o);D1=(ev(deriv(k),o)-K1*ev(deriv(J4),o))/ev(J4,o)
    K=[K1-D1+k2,D1-2*k2,k2]
    L,r=pdiv(xy(add(k,xy(mul(K,J4),-1)),2),[o,-2*o,o])
    assert all(contains0(v)for v in r+L[4:]);L=L[:4]
    b0=q0-ev(L,z)/(ev(deriv(H),z)*ev(N,z))
    V5=shape(A,T5)
    m=[v[:9]for v in V5.values()]
    s=[(dot(A[7],v[:7])-x**size(t)/size(t))/ev(H,x)for t,v in V5.items()]
    U=[solve_rect(m,[I(QF(1,j))if size(t)==j else z for t in T5],9)[0]for j in range(1,6)]
    U.append(solve_rect(m,s,9)[0])
    ts=[solve_rect(m,[-r[i]for r in V5.values()],9)[0]+[z]*(i-9)+[o]for i in (9,10,11)]
    for u in (d2,d3,o,*tail):
        a=[sum(u**(j+1)*r for j,r in enumerate(v[:5]))+v[5]*ev(H,u)for v in zip(*U,strict=True)]
        A.append(a+[z]*(len(A)-9));c.append(u)
        for r,w in zip(ctx['R'],ts,strict=True):stepadd(A,len(A)-1,w,ev(r,u))
    F6=list(shape(A,T6).values())
    tu=[]
    for j in (12,13):
        a,piv=solve_rect([r[:12]for r in F6],[-r[j]for r in F6],12)
        s=a+[z]*(j-12)+[o]
        assert all(contains0(dot(s,r[:j+1]))for r in F6)
        tu.append(s)
    ix=[0,7,8,*range(10,19)]
    lb=lambda j,ls:prod(c[j]-c[i]for i in ls if j!=i)
    nu=[o/lb(i,ix)if i in ix else z for i in range(19)]
    p7=shape(A[:15],catalog(7))
    _=solve_rect([r[:14]for r in p7.values()],[z]*len(p7),14)
    # The actual latest donor has a V7-null unit on the preceding eight
    # effective scalar sites, not just a nominal claimed donor.
    ue=[nu[i]*ev(P4,c[i])/(nu[14]*ev(P4,c[14]))for i in range(15)]
    assert all(contains0(dot(ue,v))for v in p7.values())
    p8=shape(A[:15],catalog(8))
    assert any(dot(ue,w).sign()for t,w in p8.items()if size(t)==8)
    tu.append(ue)
    bp=lambda v:-ev(L,v)/(ev(H,v)*ev(deriv(N),v))
    B=[b0]+[z]*6+[bp(x),bp(y),qe/(1-e),*[bp(v)for v in c[10:]]]
    P=[b*(1-v)for b,v in zip(B,c,strict=True)]
    assert all(P[i].sign()for i in [*ix,9]if i!=14)and contains0(P[14])and B[14].sign()
    T1=lambda u:(1-u)/2
    B1=lambda u:(1+2*u)/3
    B2=lambda u:(1+2*u+3*u*u)/6
    t=c[-1];sig=lambda u:-ev(K,t)+(u-t)/7
    gg=lambda u:t*(ev(K,u)+sig(u))-ev(K,u)*B1(u)
    P3=nod(c[-3:])
    Sb0=[a*sig(v)for a,v in zip(nu,c,strict=True)]
    Sb1=[a*gg(v)for a,v in zip(nu,c,strict=True)]
    D0=[(ev(K,c[i])+sig(c[i]))/(P[-1]*(c[i]-t)*lb(i,ix[:-1]))if i in ix[:-1]else z for i in range(18)]
    stepadd(A,18,D0,o)
    T0=[u*T1(v)+w for u,v,w in zip(P,c,Sb0,strict=True)]
    Tt=[u*T1(v)*B1(v)+w for u,v,w in zip(P,c,Sb1,strict=True)]
    WC=[u*v for u,v in zip(P,c,strict=True)]
    for j,tap in reversed(list(zip((12,13,14),tu,strict=True))):
        vr=[prod(c[i]-c[k]for k in ix if k<=j)if i in ix and i>j else z for i in range(19)]
        m=[sum(u*v**r*w for u,v,w in zip(P,c,vr,strict=True))for r in range(3)]
        h=[T0[j]-out(A,P)[j],Tt[j]-out(A,WC)[j]]
        if j==12:amp=solve_rect([m[:2],m[1:]],h,2)[0]
        else:amp=[h[0]/m[0]]
        assert any(u.sign()for u in amp)
        for i in range(j+1,19):stepadd(A,i,tap,ev(amp,c[i])*vr[i])
        assert contains0(out(A,P)[j]-T0[j])and contains0(out(A,WC)[j]-Tt[j]),j
    assert all(contains0(a-b)for a,b in zip(out(A,P),T0,strict=True))
    assert all(contains0(a-b)for a,b in zip(out(A,WC),Tt,strict=True))
    # The actual grade-nine source has its first nine purely scalar
    # donors earlier, and true V8 nullity. Its S0 moments preserve V10.
    d8=[nu[i]*ev(P3,c[i])for i in range(19)]
    f8=shape(A,catalog(8))
    assert all(contains0(dot(d8,v))for v in f8.values())
    mat=[[u[i]for i in range(16,19)]for u in (Sb0,P,WC)]
    q,di=solve_rect(mat,[z,z,2*k2/3],3)
    for i,v in zip(range(16,19),q,strict=True):stepadd(A,i,d8,v)
    S1=[s+2*k2*v/3 for s,v in zip(Sb1,d8,strict=True)]
    assert all(contains0(a-b)for a,b in zip(out(A,P),T0,strict=True))
    assert all(contains0(a-b-2*k2*v/3)for a,b,v in zip(out(A,WC),Tt,d8,strict=True))
    # Next actual quotient is immovable: at d3 its residue after the
    # d4 standard interpolation is B(d3)*(1-d3)^2/2 != 0.
    rr=d['H']*(1-d3)**2/2
    assert rr.sign()
    A.append([(u-v)/q0 for u,v in zip(P,out(A,B),strict=True)])
    c.append(o);B.append(q0);P.append(z);Sb0.append(z);S1.append(z)
    assert all(contains0(a-b)for a,b in zip(out(A,B),P,strict=True))
    assert all(contains0(sum(r,z)-q)for r,q in zip(A,c,strict=True))
    G6=shape(A,T6)
    for j in range(5):
        Q0=out(A,[b*c**j for b,c in zip(P,c,strict=True)])
        z0=[v-p*(1-x)*sum((k+1)*x**k for k in range(j+1))/((j+1)*(j+2))for v,p,x in zip(Q0,P,c,strict=True)]
        assert all(contains0(dot(z0,r))for r in G6.values())
    print('Physical full pA/pCA, real high pivots',[u.show()for u in di],
          'and next independent quotient',rr.show(),flush=True)
    return A,c,B,P,Sb0,S1

def review(tup):
    A,c,B,P,S0,S1=tup
    U={};cnt=[0]*6;bad=None;total=0
    for t in families(12):
        k=n(t);flat=all(n(u)<=5 for u in t)
        r=[prod((U[u][i]for u in t),start=I(1))for i in range(20)]
        if k<=10:assert contains0(dot(S0,r));cnt[0]+=1
        if k<=9:assert contains0(dot(S1,r));cnt[1]+=1
        if k<=11:U[t]=[k*dot(v,r[:i])for i,v in enumerate(A)]
        pb=dot(P,r)-I(QF(1,k*(k+1)));bb=dot(B,r)-I(QF(1,k))
        if k<=9:assert contains0(pb);cnt[2]+=1
        if k<=10:assert contains0(bb);cnt[3]+=1
        if flat and k<=11:assert contains0(pb);cnt[4]+=1
        if flat:assert contains0(bb);cnt[5]+=1
        if k==11 and bb.sign()and bad is None:bad=t,bb
        total+=1
    assert cnt==[1205,486,486,1205,572,913]and total==7813 and bad
    print('Actual full ordinary census',total,'certificate counts',cnt,flush=True)
    print('Separated next order-eleven failure',bad[0],bad[1].show(),flush=True)
if __name__=='__main__':
    z=full_pair()
    if '--all'in sys.argv:review(z)
