"""Real endpoint-corrected mode, exact rank ladder and original tree replay."""
from exact_early import *
from physical import out,n,families
from math import prod


def mesh(P):
    h,k,J,F,refs=(P[s]for s in ('h','k','J','F','refs'))
    z,o=I(0),I(1);R=[z,*refs,o];Z=nod(P['clk']);Fp=lambda a:ev(F,a)
    t,s=I(Q(-1,4)),I(Q(5,4));eps=I(Q(1,10**8))
    qm=[]
    for r in R:
        l,rest=pdiv(h,[-r,o]);assert all(contains0(a)for a in rest)
        qm.append(sum(v/(j+1)for j,v in enumerate(l))/ev(deriv(h),r))
    assert all(q.sign()==1 for q in qm)
    for j in range(12):assert contains0(sum(q*r**j for q,r in zip(qm,R,strict=True))-Q(1,j+1))
    L=[z]*5
    for ix,r in enumerate(refs):
        l=nod([a for i,a in enumerate(refs)if i!=ix]);g=ev(l,r)
        q=Fp(r)**2/(qm[ix+1]*ev(Z,r)*g*g)
        assert q.sign() and g.sign()
        L=add(L,xy(l,q))
    T=add(mul([t*s,-t-s,o],J),xy(L,eps));N=mul(Z,T)
    intervals=[('-2501/10000','-2499/10000'),('12499/10000','12501/10000')]+[
        (str(Q(a,10000)),str(Q(b,10000))) for a,b in [(848,850),(2655,2657),(4999,5001),(7344,7345),(9150,9152)]]
    tail=[ibro(T,Q(l),Q(r),153)for l,r in intervals]
    assert all(ev(deriv(T),r).sign()for r in tail)
    sites=P['clk'][:-1]+tail+[o]
    W=sites+refs+[I(P['e'])]
    assert all((a-b).sign()for i,a in enumerate(W)for b in W[:i])
    def mu(B):return sum(q*ev(B,r)/Fp(r)for q,r in zip(qm,R,strict=True))
    assert contains0(mu(N))
    for i in range(4):
        assert contains0(sum(q*r**i*ev(N,r)/Fp(r)**2 for q,r in zip(qm,R,strict=True)))
    b=[]
    for a in sites:
        l,rest=pdiv(N,[-a,o]);assert all(contains0(v)for v in rest)
        b.append(Fp(a)*mu(l)/ev(deriv(N),a))
    assert all(t.sign()for t in b) and (b[-1]-qm[-1]).sign()
    for i,(a,v)in enumerate(zip(sites,b,strict=True)):
        base=qm[0]if i==0 else (qm[-1]if i==len(b)-1 else z)
        paid=base-eps*Fp(a)**2/(ev(deriv(N),a)*ev(J,a))
        assert contains0(v-paid)
    val=lambda q:ev(k,q)/Fp(q)
    xend=qm[-1]*val(o)
    corrections=[val(a)if i!=len(sites)-1 else val(a)-xend/b[-1]for i,a in enumerate(sites)]
    assert xend.sign() and corrections[-1].sign()
    hh=[P['H'](a)for a in sites]
    assert all(contains0(sum(w*a**j for w,a in zip(b,sites,strict=True))-Q(1,j+1))for j in range(12))
    assert all(contains0(sum(w*h*a**j for w,h,a in zip(b,hh,sites,strict=True)))for j in range(7))
    assert all(contains0(sum(w*h*h*a**j for w,h,a in zip(b,hh,sites,strict=True)))for j in range(2))
    assert all(contains0(sum(w*z*a**j for w,z,a in zip(b,corrections,sites,strict=True)))for j in range(6))
    assert contains0(sum(w*z*h for w,z,h in zip(b,corrections,hh,strict=True)))
    print('Seven strict real remesh sites, all ordinary weights live:',[a.show()for a in tail],flush=True)
    print('Exact three rational square/cross guards and six corrected endpoint moments. Actual b20−q_ref(1):',(b[-1]-qm[-1]).show(),flush=True)
    return sites,b,tail,corrections,xend


def tableau(P):
    sites,weights,tail,catch,xend=mesh(P);A,back,g=physical(P);z,o=I(0),I(1)
    front=list(A)
    for a in tail:A.append(back(a,front)+[z]*(len(A)-len(front)))
    provisional=back(o,front)+[z]*7
    c=[sum(a,z)for a in A[:7]]+sites[1:];b=weights[:1]+[z]*6+weights[1:]
    p=[(1-a)*w for a,w in zip(c,b,strict=True)]
    A.append([(ai-bi)/b[-1]for ai,bi in zip(p[:-1],out(A,b),strict=True)])
    assert len(A)==20 and all(len(a)==i for i,a in enumerate(A))
    assert all(contains0(sum(a,z)-s)for a,s in zip(A,c,strict=True))
    assert all(contains0(u-v)for u,v in zip(p,out(A,b),strict=True))
    V6=shape(A,T6);defect=None
    for t,w in V6.items():
        expect=xend*ev(g[t],o)/b[-1]
        actual=dot([a-b for a,b in zip(A[-1],provisional,strict=True)],w[:-1]);
        assert contains0(actual-expect)
        if actual.sign()and defect is None:defect=(t,actual)
    assert defect and size(defect[0])==6
    print('Terminal exact correction on one actual size-six tree:',defect[0],defect[1].show(),flush=True)
    idx=[0,*range(7,19)];v=[z]*20
    for i in idx:v[i]=ev(P['F'],c[i])/prod(c[i]-c[j]for j in idx if j!=i)
    assert all(v[j].sign()for j in idx)
    return A,c,b,p,v


def census(T):
    A,c,b,p,nu=T;z,o=I(0),I(1);U={};frames={};failed=None;sizes=[0]*7
    W=[]
    for j in range(5):
        Tg=lambda q:(1-q)*sum((i+1)*q**i for i in range(j+1))/((j+1)*(j+2))
        W.append([a-w*Tg(q)for a,w,q in zip(out(A,[w*r**j for w,r in zip(p,c,strict=True)]),p,c,strict=True)])
    for t in families(12):
        k=n(t);g=[prod((U[a][i]for a in t),start=o)for i in range(20)]
        if k<=6:assert all(contains0(dot(w,g))for w in W);sizes[0]+=1
        if k<=7:assert contains0(dot(p,g)-Q(1,k*(k+1)));sizes[1]+=1
        if k<=8:assert contains0(dot(b,g)-Q(1,k));sizes[2]+=1
        if all(n(a)<=6 for a in t):
            if k<=11:assert contains0(dot(p,g)-Q(1,k*(k+1)));sizes[3]+=1
            assert contains0(dot(b,g)-Q(1,k));sizes[4]+=1
        if k<=10:assert contains0(dot(nu,g));sizes[5]+=1
        if k==9 and failed is None:
            v=dot(b,g)-Q(1,k)
            if v.sign():failed=t,v
        if k<=11:
            U[t]=[k*dot(a,g[:i])for i,a in enumerate(A)]
            if k<=7 or all(not a for a in t) or (sum(n(a)==1 for a in t)>=1 and len([a for a in t if a])==1):
                frames[t]=g
        sizes[-1]+=1
    assert sizes==[37,85,200,912,1653,1205,7813] and failed
    for k,r in [(6,12),(7,15),(8,16),(9,17),(10,18),(11,20)]:
        f=[v[:-1]if k<=10 else v for t,v in frames.items()if n(t)<=k]
        _,ps=solve_rect(f,[z]*len(f),r)
        assert all(I.box(v).sign()for v in ps)
    print('Original all-shape census, actual V10 carrier, actual V6 to V11 ranks:',sizes,[12,15,16,17,18,20],flush=True)
    print('Separated order-nine failure:',failed[0],failed[1].show(),flush=True)

if __name__=='__main__':
    P=early();T=tableau(P);census(T)
