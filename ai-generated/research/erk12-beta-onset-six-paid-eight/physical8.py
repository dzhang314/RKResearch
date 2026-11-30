"""Strict real physical tableau attached to the certified five-gate root."""
from gates_exact import *
from root_box import C, point, nz, sign, audit, Y
from math import prod
from mesh import trees, n, out, Tg

def zero(v):return C(v).contains(0)
def apply(v,t):return dot(v,t[:len(v)])

def rect(v,rhs,w,verify=True):
    rows=[list(u[:w])+[b]for u,b in zip(v,rhs,strict=True)]
    for j in range(w):
        inds=[i for i in range(j,len(rows))if sign(C(rows[i][j]))]
        assert inds,('nonseparated true rank',j,w)
        i=max(inds,key=lambda k:abs(point(C(rows[k][j]))))
        rows[i],rows[j]=rows[j],rows[i]
        f=nz(rows[j][j])
        rows[j]=[z/f for z in rows[j]]
        for i in range(j+1,len(rows)):
            t=rows[i][j]
            if t:rows[i]=[a-t*b for a,b in zip(rows[i],rows[j],strict=True)]
    out=[C(0)]*w
    for j in reversed(range(w)):out[j]=rows[j][-1]-sum(a*b for a,b in zip(rows[j][j+1:-1],out[j+1:]))
    if verify:assert all(zero(apply(out,a)-b)for a,b in zip(v,rhs,strict=True))
    return out

def clocks():
    e,x=e0,x0
    seed=[[Q(a)*e for a in b.split()]for b in rows]
    B=[Q(a)*e for a in weights_literal.split()]
    assert all(dot(B,z)==e**size(t)/size(t)for t,z in shape(seed,T6).items())
    seed.append(B)
    for q0 in (x,Y):
        V5=shape(seed,T5);vs=[q0**size(t)/size(t)for t in V5]
        a,pv=exact_solve(list(V5.values()),vs,len(seed))
        assert all(pv) and all(dot(a,b)==v for b,v in zip(V5.values(),vs,strict=True))
        seed.append(a)
    return seed
from arith import weights as weights_literal

def low(D):
    y,d,pole=D['y'],D['d'],D['pole'];x=C(x0);F=lambda c:nz(c-pole)
    K0=[C(0),*map(C,J)]
    K=lambda z:ev(K0,z)/F(z)
    AA=clocks()
    V0=shape(AA,T6)
    A=[list(map(C,a))for a in AA];V6=shape(A,T6)
    delta={}
    for t,v in V0.items():
        m=size(t)
        d0=C(x0**m/m-apply(AA[8],v))/nz(K(x))
        d1=C(Y**m/m-apply(AA[9],v))/nz(K(y))
        q=(d1-d0)/(y-x)
        delta[t]=[d0-q*x,q]
    assert all(zero(z)for t,a in delta.items()if size(t)<=5 for z in a)
    assert any(sign(a[0]*b[1]-a[1]*b[0])for a in delta.values()for b in delta.values())
    R=lambda t,q:q**size(t)/size(t)-K(q)*ev(delta[t],q)
    A.append(rect(list(V6.values()),[R(t,d)for t in V6],10))
    VV=shape(A,T6)
    for i,q in enumerate([C(0),C(e0),x,y,d]):
        j=[0,7,8,9,10][i]
        assert all(zero(apply(A[j],v)-R(t,q))for t,v in VV.items())
    def decode(q):
        return rect(list(VV.values()),[R(t,q)for t in VV],11)
    return A,decode

def assembly(D):
    zero0,one=C(0),C(1);Fi=lambda c:nz(c-D['pole'])
    A,decode=low(D)
    tail=[*D['layout'],C(Q(1,8)),C(Q(3,5)),C(Q(6,5))]
    site=[zero0,C(e0),C(x0),D['y'],D['d'],*tail,one]
    assert all(sign(a-b)for i,a in enumerate(site)for b in site[:i])
    for a in tail:A.append(decode(a)+[zero0]*(len(A)-11))
    es=[0,*range(7,20)];idx=es[:-1]
    c=[sum(a,zero0)for a in A[:7]]+site[1:];assert len(c)==20
    N=nod(site)
    mu=lambda P:sum(w*a for w,a in zip(D['mom'],P))
    b=[zero0]*20
    for j in es:b[j]=Fi(c[j])*mu(trim(N,c[j]))/nz(ev(deriv(N),c[j]))
    assert all(sign(b[j])for j in es)
    p=[w*(1-z)for w,z in zip(b,c,strict=True)]
    for j in range(12):assert zero(dot(b,[v**j for v in c])-C(Q(1,j+1)))
    for i in range(14):assert zero(sum(b[j]*c[j]**i/Fi(c[j])for j in es)-D['mom'][i])

    for m,ds,G,R in D['classes']:
        before={7:11,8:14}[m]; after=before+len(ds)
        Vprev=shape(A,catalog(m-1));Vm=shape(A,catalog(m))
        rect(list(Vprev.values()),[zero0]*len(Vprev),before,False)
        rect(list(Vm.values()),[zero0]*len(Vm),after,False)
        taps=[]
        for i in range(before,after):
            q=rect(list(Vprev.values()),[-v[i]for v in Vprev.values()],before)+[zero0]*(i-before)+[one]
            assert any(sign(apply(q,v))for v in Vm.values())
            taps.append(q)
        alpha=[None]*len(ds)
        for j in reversed(range(len(ds))):
            a=R[j]
            for i in range(j+1,len(ds)):a=add(a,xy(alpha[i],-ev(G[j],ds[i])/Fi(ds[i])))
            alpha[j]=xy(a,Fi(ds[j])/nz(ev(G[j],ds[j])))
        for j,a in enumerate(alpha):
            assert all(zero(ev(a,c[i]))for i in idx if i<=before+j)
            for i in range(before+j+1,19):
                fac=ev(a,c[i])/Fi(c[i])
                A[i]=[v+fac*w for v,w in zip(A[i],taps[j]+[zero0]*(i-len(taps[j])),strict=True)]
        for Gj,Rj in zip(G,R,strict=True):
            v=[ev(Gj,c[i])/Fi(c[i])if i in idx else zero0 for i in range(19)]
            assert all(zero(apply(A[i],v)-ev(Rj,c[i])/Fi(c[i]))for i in idx)
        print('Full actual lower/current rank:',m,before,after,'and all strict quotient tap reads verified.',flush=True)
    V=out(A,b[:-1]); A.append([(u-v)/b[-1]for u,v in zip(p[:-1],V,strict=True)])
    assert len(A)==20 and all(len(a)==i for i,a in enumerate(A))
    assert all(zero(sum(a,zero0)-q0)for a,q0 in zip(A,c,strict=True))
    assert all(zero(ai-bi)for ai,bi in zip(out(A,b),p,strict=True))
    nu=[zero0]*20
    for i in idx:nu[i]=Fi(c[i])/prod(nz(c[i]-c[j])for j in idx if j!=i)
    return A,c,b,p,nu

def original(T):
    A,c,b,p,nu=T;U={};F0={}
    W=[[u-v*Tg(j,z)for u,v,z in zip(out(A,[w*s**j for w,s in zip(p,c,strict=True)]),p,c,strict=True)]
        for j in range(5)]
    counts=[0]*11;fail=None;pFail=None
    for t in trees(12):
        m=n(t)
        v=[prod(U[g][i]for g in t)for i in range(20)]
        k=dot(b,v)-C(Q(1,m));l=dot(p,v)-C(Q(1,m*(m+1)))
        for j,s in enumerate([8,8,8,7,6]):
            if m<=s:assert zero(dot(v,W[j]));counts[j]+=1
        if m<=9:assert zero(l);counts[5]+=1
        if m<=10:assert zero(k);counts[6]+=1
        if all(n(g)<=6 for g in t):
            if m<=11:assert zero(l);counts[7]+=1
            assert zero(k);counts[8]+=1
        if m<=10:assert zero(dot(nu,v));counts[9]+=1
        if m==11 and fail is None and sign(k):fail=(t,k)
        if m==10 and pFail is None and sign(l):pFail=(t,l)
        if m<=11:U[t]=[m*apply(a,v)for a in A];F0[t]=v
        counts[-1]+=1
    assert counts==[200,200,200,85,37,486,1205,912,1653,1205,7813] and fail and pFail
    A1,c1,b1,p1,nu1=T
    for m,r in [(6,11),(7,14),(8,16),(9,17),(10,18),(11,19)]:
        V=[v for t,v in F0.items()if n(t)<=m]
        rect(V,[C(0)]*len(V),r,False)
    print('Independent leaf-graft original census and all actual W adjoint payouts:',counts,flush=True)
    print('First-Beta nine, ordinary exact ten; separated p10 and b11 failures:',pFail,fail,flush=True)

if __name__=='__main__':original(assembly(audit()))
