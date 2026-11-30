"""Literal genuine mixed repeated d2: first three adjoints and true V7 last read."""
from mixed_root import *
from physical import stepadd

def physical_mixed():
    A,c,*_=live()
    A=[list(a)for a in A[:12]];c=c[:12]
    d=certify_mixed();ctx=d['x']
    x,y,e,q0,d2,d3,M,K,G,C4,P2,P3,P4,L,J4,H=[q for q in (
        c[7],c[8],c[9],I(QF(1,42)),d['d2'],d['d3'],d['M'],d['K'],d['G'],d['C4'],d['P2'],d['P3'],d['P4'],d['L3'],ctx['j'],ctx['h'])]
    z=I(0);o=I(1);qe=I(QF(64,525));sc=d['scale']
    T=[d[k]for k in ('v','a','b','t')]
    N=mul(nod([x,y]),mul(C4,P4));assert len(N)==11
    L=xy(L,sc);K=xy(K,sc);G=xy(G,sc)
    B0=q0-ev(L,z)/(ev(deriv(H),z)*ev(N,z))
    V5=shape(A,T5)
    F5=[v[:9]for v in V5.values()]
    rr=[(dot(A[7],v[:7])-x**size(t)/size(t))/ev(H,x)for t,v in V5.items()]
    V=[solve_rect(F5,[I(QF(1,j))if size(t)==j else z for t in T5],9)[0]for j in range(1,6)]
    V.append(solve_rect(F5,rr,9)[0])
    Re=[solve_rect(F5,[-v[i]for v in V5.values()],9)[0]+[z]*(i-9)+[o]for i in (9,10,11)]
    def base(r):
        row=[sum(r**(j+1)*w for j,w in enumerate(v[:5]))+v[5]*ev(H,r)for v in zip(*V,strict=True)]
        i=len(A);A.append(row+[z]*(i-9));c.append(r)
        for f,w in zip(ctx['R'],Re,strict=True):stepadd(A,i,w,ev(f,r))
    base(d2);base(d3)
    F6=list(shape(A,T6).values());sources=[]
    for j in (12,13):
        u=solve_rect([v[:12]for v in F6],[-v[j]for v in F6],12)[0]+[z]*(j-12)+[o]
        assert all(contains0(dot(u,v[:j+1]))for v in F6)
        sources.append(u)
    A.append(A[12]+[z,z]);c.append(d2)
    for r in T:base(r)
    assert len(A)==19
    ix=[0,7,8,10,11,12,13,15,16,17,18]
    nu=[o/prod(c[i]-c[j]for j in ix if j!=i)if i in ix else z for i in range(19)]
    bw=lambda t:-ev(L,t)/(ev(H,t)*ev(deriv(N),t))
    b=[B0]+[z]*6+[bw(x),bw(y),qe/(1-e),bw(c[10]),bw(c[11]),2*bw(d2)/3,bw(d3),bw(d2)/3,*[bw(r)for r in T]]
    assert all(b[i].sign()for i in [*ix,9,14])
    p=[a*(1-r)for a,r in zip(b,c,strict=True)]
    assert all(p[i].sign()for i in [*ix,9,14])
    pp=[[a*r**j for a,r in zip(p,c,strict=True)]for j in range(3)]
    t=T[-1];sig=-ev(K,t);kt=K[1]
    S0=[sig*w for w in nu]
    d9=[nu[i]*(c[i]-t)if i in ix[:-1]else z for i in range(19)]
    d8=[nu[i]*ev(P2,c[i])if i in ix[:-2]else z for i in range(19)]
    d7=[nu[i]*ev(P3,c[i])if i in ix[:-3]else z for i in range(19)]
    qa=[d['lam']/(nu[i]*ev(deriv(P2),c[i]))if i in (17,18)else z for i in range(19)]
    ra=[d['mu']/(nu[i]*ev(deriv(P3),c[i]))if i in (16,17,18)else z for i in range(19)]
    gamma=[dot(q,qa)for q in pp];rho=[dot(q,ra)for q in pp]
    assert contains0(gamma[0]-sc*d['g'])and contains0(rho[0]-sc*d['rho'])
    Ksig=add(K,[sig])
    BB1=[I(QF(1,3)),I(QF(2,3))];BB2=[I(QF(1,6)),I(QF(1,3)),I(QF(1,2))]
    W1=add(add(xy(Ksig,t),xy(P2,gamma[1])),add(add(xy(P3,rho[1]),xy(mul(BB1,G),-1)),xy(P4,2*rho[0]/3)))
    W2=add(add(xy(Ksig,t*t),xy(P2,gamma[2])),add(add(xy(P3,rho[2]),xy(mul(BB2,G),-1)),
            mul(P4,[gamma[0]/2+rho[0]*(I(QF(1,3))+T[0]/2),rho[0]/2])))
    assert all(contains0(v)for v in W1[2:]+W2[4:])
    S=[S0,[u*ev(W1[:2],r)for u,r in zip(nu,c,strict=True)],[u*ev(W2[:4],r)for u,r in zip(nu,c,strict=True)]]
    Tf=lambda j,r:(1-r)*sum((k+1)*r**k for k in range(j+1))/((j+1)*(j+2))
    targ=[[a*Tf(j,r)+u for a,r,u in zip(p,c,S[j],strict=True)]for j in range(3)]
    stepadd(A,18,d9,kt/p[18])
    for i in (16,17,18):
        stepadd(A,i,d7,ra[i]);stepadd(A,i,d8,qa[i])
    # The rough copy's own two highest adjoints are paid by its contrast.
    # The third adjoint may leave a contrast since these actual twins
    # agree through V7.
    con=[z]*15;con[12]=-o;con[14]=o
    D3=nod([c[i]for i in ix[:7]])
    mom=[sum(p[i]*c[i]**j*ev(D3,c[i])for i in range(15,19))for j in range(4)]
    kv,_=solve_rect([mom[:2],mom[1:3]],[targ[0][14],targ[1][14]],2)
    for i in range(15,19):stepadd(A,i,con,ev(kv,c[i])*ev(D3,c[i]))
    chi=out(A,pp[2])[14]-targ[2][14]
    S[2][14]+=chi;S[2][12]-=chi;targ[2][14]+=chi;targ[2][12]-=chi
    mix=[]
    for j,tap in reversed(list(zip((12,13),sources,strict=True))):
        D=nod([c[i]for i in ix if i<=j])
        recv=[i for i in ix if i>j]
        moment=[sum(p[i]*c[i]**k*ev(D,c[i])for i in recv)for k in range(4)]
        d0=[targ[k][j]-out(A,pp[k])[j]for k in range(3)]
        deg=2 if j==12 else 1
        mat=[moment[k:k+deg]+[p[14]*d2**k]for k in range(3)]
        sol,_=solve_rect(mat,d0,deg+1)
        ep=sol[-1];mix.append(ep)
        for i in recv:stepadd(A,i,tap,ev(sol[:-1],c[i])*ev(D,c[i]))
        stepadd(A,14,tap,ep)
        assert all(contains0(out(A,pp[k])[j]-targ[k][j])for k in range(3))
    assert mix[0].sign()and mix[1].sign()
    assert all(contains0(a-b)for v,w in zip(pp,targ,strict=True)for a,b in zip(out(A,v),w,strict=True))
    assert all(contains0(A[14][i]-(A[12][i]if i<12 else z)
                        -sum(r*(tp[i]if i<len(tp)else z)for r,tp in zip(mix,sources[::-1],strict=True)))for i in range(14))
    assert all(contains0(sum(r,z)-v)for r,v in zip(A,c,strict=True))
    assert any(A[i][14].sign()for i in range(15,19))
    v7=shape(A[:14],catalog(7));_,pv=solve_rect(list(v7.values()),[z]*len(v7),14)
    assert all(I.box(p).sign()for p in pv)
    A.append([(u-v)/q0 for u,v in zip(p,out(A,b),strict=True)])
    c.append(o);b.append(q0);p.append(z)
    for v in S:v.append(z)
    assert all(contains0(u-v)for u,v in zip(out(A,b),p,strict=True))
    V6=shape(A,T6)
    for j in range(5):
        a=out(A,[u*r**j for u,r in zip(p,c,strict=True)])
        assert all(contains0(dot([q-u*Tf(j,r)for q,u,r in zip(a,p,c,strict=True)],v))for v in V6.values())
    print('Physical mixed early paid receipts at d2,d3:',[a.show()for a in mix[::-1]],flush=True)
    print('All original three transpose rows true on V10/V9/V7 and five projected V6 preserved; actual first14 V7 rank full.',flush=True)
    return A,c,b,p,S

def replay_mixed(d):
    A,c,b,p,S=d
    U={};counts=[0]*7;m=0;fail=None;copy=None
    for t in families(12):
        k=n(t);ff=all(n(u)<=5 for u in t)
        f=[prod((U[u][i]for u in t),start=I(1))for i in range(20)]
        for j,h in enumerate((10,9,7)):
            if k<=h:assert contains0(dot(S[j],f));counts[j]+=1
        if k<=7:assert contains0(f[12]-f[14])
        if k==8 and (f[12]-f[14]).sign()and copy is None:copy=t
        if k<=11:U[t]=[k*dot(r,f[:i])for i,r in enumerate(A)]
        ab=dot(b,f)-I(QF(1,k));ap=dot(p,f)-I(QF(1,k*(k+1)))
        if k<=10:assert contains0(ap);counts[3]+=1
        if k<=11:assert contains0(ab);counts[4]+=1
        if ff and k<=11:assert contains0(ap);counts[5]+=1
        if ff:assert contains0(ab);counts[6]+=1
        if k==12 and ab.sign() and fail is None:fail=t,ab
        m+=1
    assert m==7813 and counts==[1205,486,85,1205,3047,572,913]and fail and copy
    print('All actual 7813 trees; carrier/p10/b11/flat',counts,'true first twin grade8',copy,flush=True)
    print('Separated ordinary12 failure',fail[0],fail[1].show(),flush=True)
if __name__=='__main__':
    d=physical_mixed()
    if '--all'in sys.argv:replay_mixed(d)
