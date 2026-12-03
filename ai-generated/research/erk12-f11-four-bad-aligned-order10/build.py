"""Literal live scalar/actuator and strict chronological real order-ten witness."""
from alignment import setup,t0,x0,y0,md,S,X,read_rf,rpq
from arithmetic import ar,pval,pad,mul,fprod,split,I,dot,det,zero,esign,Nprime,bez,solve,rank_lower,Z,O
from flint import arb,fmpq,ctx
from itertools import combinations
from math import prod
from hashlib import sha256
import json
ctx.prec=1300

def old_exact(theta,x,y,hx,hy):
    sig=read_rf(md.sigma,theta)
    data=md.OPENING.read_bytes()
    assert sha256(data).hexdigest()==md.SOURCE
    o=json.loads(data)
    def val(a):
        p,q=[pval(list(map(ar,r)),ar(theta)) for r in a]
        assert 0 not in q
        return p/q
    assert all(0 not in val(a)for a in o["pivots"])
    rho=ar(theta)
    A=[[val(a)/rho for a in r]for r in o["A"]]
    D8=[[rho**j*val(a)for a in r]for j,r in enumerate(o["Pi"])]
    u=list(map(ar,rpq(md.U,theta,5)))
    s=ar(sig); ax=ar(x); ay=ar(y)
    d=pval(u,s)
    assert 0 not in d
    u=[a/d for a in u]
    def ec(D,x):return [pval(list(q),x)for q in zip(*D,strict=True)]
    def ic(D,x):return [I(list(q),x)for q in zip(*D,strict=True)]
    cov=[-a for a in ec(D8,s)]+[O]
    A.append(ic(D8,s))
    D9=[[a+u[j]*v for a,v in zip(row+[Z],cov,strict=True)]
        for j,row in enumerate(D8)]+[[Z]*9]
    qx=[-v for v in ec(D9,ax)]+[O,Z]
    qy=[-v for v in ec(D9,ay)]+[Z,O]
    A.extend([ic(D9,ax),ic(D9,ay)+[Z]])
    D=[[v+ar(hx[j])*u+ar(hy[j])*w for v,u,w in zip(r+[Z,Z],qx,qy,strict=True)]
        for j,r in enumerate(D9)]
    # These actual primitive identities of D9 are part of the full two-mode binding.
    for i,c in ((0,Z),(7,O),(8,s),(9,ax),(10,ay)):
        check=ic(D9,c)+[Z,Z]
        for u,v in zip(check,A[i]+[Z]*(11-i),strict=True):zero(u-v)
        for j,v in enumerate(ec(D,c)):zero(v-int(i==j))
    return A,D,[qx,qy]

def selected_root(g,idx):
    rr=g.intervals(eps=S.Rational(1,10**166))
    assert len(rr)==5 and all(m==1 and 0<l<h<1 for (l,h),m in rr)
    (l,h),m=rr[idx]
    def fq(z):
        a,b=S.fraction(z)
        return fmpq(int(a),int(b))
    l,h=map(fq,(l,h))
    return arb((l+h)/2,(h-l)/2)

def build(emit=False,idx=2,mesh=("1/20","3/20","1/4","9/25","1/2","7/10","9/10"),debug=False):
    g,sites,M0,hx,hy,Js=setup()
    rho=selected_root(g,idx)
    mu0=[[ar(h)for h in v]for v in M0]
    sites0=list(map(ar,sites))
    Sbad=[rho*x for x in sites0]
    J=[[ar(a)for a in reversed(f.all_coeffs())]for f in Js]
    tar=[-x*pval(J[1],x)for x in Sbad]
    mu=[[rho*x for x in v]for v in mu0]
    c,piv,pv=solve(mu[:2],tar[:2])
    assert piv==[0,1] and 0 not in c[0]
    zero(dot(mu[2],c)-tar[2])
    tap=(dot(mu[3],c)-tar[3])/c[0]
    esign(tap)
    mu[3][0]-=tap
    zero(dot(mu[3],c)-tar[3])
    assert all(0 not in det(u,v)for u,v in combinations(mu,2))
    E=[[pval(h,x)for h in J]for x in Sbad]
    def d3(A):
        return sum(((-1)**j*A[0][j]*det([A[1][i]for i in range(3)if i!=j],
                                       [A[2][i]for i in range(3)if i!=j])
                    for j in range(3)),Z)
    beta=[(-1)**j*d3(E[:j]+E[j+1:])for j in range(4)]
    for x in beta:esign(x)
    U=[sum(a*v[i]/x for a,v,x in zip(beta,mu,Sbad,strict=True))for i in range(2)]
    V=[sum(a*v[i] for a,v in zip(beta,mu,strict=True))for i in range(2)]
    j=max(range(2),key=lambda j:abs(float(U[j].mid())))
    esign(U[j])
    z=V[j]/U[j]
    for a,b in zip(U,V,strict=True):zero(a*z-b)
    old=[Z]+Sbad
    raw=list(map(ar,mesh))+[O]
    nodes=old+raw
    assert all(0 not in x-y for i,x in enumerate(nodes)for y in nodes[:i])
    assert all(0 not in z-x for x in nodes)
    K=fprod(old)
    K4=fprod(Sbad)
    N=fprod(raw)
    p=mul([-O,O],[-z,O])
    Q=[]
    ix=max(range(4),key=lambda i:abs(float(beta[i].mid())))
    for a in range(2):
        R=[-m[a]*(x-z)/x for m,x in zip(mu,Sbad,strict=True)]
        co,piv,pn=solve(E[:ix]+E[ix+1:],R[:ix]+R[ix+1:])
        assert piv==[0,1,2]
        for e,r in zip(E,R,strict=True):zero(dot(e,co)-r)
        pol=[sum(t*f[j]for t,f in zip(co,[pad(f,7)for f in J],strict=True))for j in range(7)]
        Q.append(mul([-O,O],pol))
    combo=[a*c[0]+b*c[1]for a,b in zip(*Q,strict=True)]
    for a,b in zip(combo,mul(p,J[1]),strict=True):zero(a-b)
    qval=[pval(q,z)for q in Q]
    av=max(range(2),key=lambda i:abs(float(qval[i].mid())))
    esign(qval[av])
    Bs=[bez(q,N,K)for q in Q]
    xi=-pval(Bs[av],z)/qval[av]
    for a,q in enumerate(Q):zero(pval(Bs[a],z)+xi*qval[a])
    weights=[]
    for i,x in enumerate(nodes):
        C=fprod(nodes[:i]+nodes[i+1:])
        weights.append((I(C)+xi)/pval(C,x))
    for k in range(12):zero(dot(weights,[c**k for c in nodes])-O/(k+1))
    b0=weights[:5]
    lam=weights[5:]
    assert all(0 not in u for u in lam)
    if emit:print("live raw ordinary weights lower bound",min(abs(u).lower() for u in lam).str(8))
    le=[]
    for i,cx in enumerate(Sbad,1):
        l=fprod(old[:i]+old[i+1:])
        d=pval(l,cx)
        le.append([t/d for t in l])
    D=[]
    for a,q in enumerate(Q):
        f=[u+xi*v for u,v in zip(Bs[a],q,strict=True)]
        r,e=split(f,O)
        zero(e)
        G,e=split(r,z)
        zero(e)
        for s,l,u in zip(Sbad,le,mu,strict=True):
            zero(I(mul(l,q)))
        D.append([pval(G,x)/(pval(K4,x)*lam[i]*Nprime(x,raw,i))
                  for i,x in enumerate(raw)])
        for m in range(6):
            zero(dot(lam,[g*x**m for g,x in zip(D[-1],raw,strict=True)])-
                 sum(w*x**m*u[a]for w,x,u in zip(b0[1:],Sbad,mu,strict=True)))
    T=[O-x for x in raw]
    d1=[pval(p,x)/(pval(K,x)*Nprime(x,raw,i))for i,x in enumerate(raw)]
    f=-lam[-2]*T[-2]**2/(2*d1[-2])
    d1=[u*f for u in d1]
    for m in range(5):zero(dot(d1,[pval(K,x)*x**m for x in raw]))
    HM=[]
    for a,U in enumerate(D):
        R=[[x**m*v+sum(s**m*z[a]*pval(l,x)for s,z,l in zip(Sbad,mu,le,strict=True))
                          for x,v in zip(raw,U,strict=True)] for m in range(4)]
        for f in R:zero(dot(d1,f))
        HM.append(R)
    rr=[]
    for n in range(7,11):
        h=[[pval(K,x)*x**j for x in raw]for j in range(n-5)]
        for c in HM:h+=c[:n-6]
        rr.append(rank_lower(h))
    if emit:
        print("exact simple quintic scale",rho.str(22),"literal tap",tap.str(18))
        print("second cofactor root and live scalar mesh",z.str(18),"extra mass",xi.str(18))
        print("positive modal guards, 12 scalar and original coupled reads; true eligible ranks 7...10",rr)
    if debug:return rho,tap,z,xi,lam,d1,D,rr
    # A direct rank-safe chronological order-ten word solve.  Exact cost-two
    # gates give d1, while two cubic cofactor polynomials pay the cost-three
    # reads on all original eligible size-seven sources.
    om=[v/u for v,u in zip(d1,lam,strict=True)]
    J=[]
    M=[[Z]*8 for _ in range(8)]
    def interp(j,t):
        return sum(w[j]*prod(((t-u[0])/(w[0]-u[0]) for i,u in enumerate(J)if i!=h),start=O)
                   for h,w in enumerate(J))
    for i in range(6,-1,-1):
        tail=list(range(i+1,7))
        target=T[i]**2/2+om[i]
        if tail and i>=3:
            M[6][i]=target/T[6]
        if i<=2:
            fit=[target,T[i]**3/3+om[i]*interp(1,T[i]),om[i]*interp(2,T[i])]
            for Js in combinations(tail,3):
                Ksys=[[T[j]for j in Js],[T[j]**2 for j in Js],[om[j]for j in Js]]
                if 0 not in d3(Ksys):
                    out,ps,pi=solve(Ksys,fit)
                    assert ps==[0,1,2]
                    for j,v in zip(Js,out,strict=True):M[j][i]=v
                    break
            else:
                raise AssertionError("no chronological three-feature donor")
        M[7][i]=T[i]-sum((M[j][i]for j in tail),Z)
        r1=sum((T[j]*M[j][i]for j in tail),Z)
        r2=sum((T[j]**2*M[j][i]for j in tail),Z)
        rd=sum((om[j]*M[j][i]for j in tail),Z)
        zero(r1-target)
        if i>=3:
            J.append((T[i],(r2-T[i]**3/3)/om[i],rd/om[i]))
    for i in range(8):
        zero(sum(M[j][i]for j in range(8))-T[i])
        zero(sum(T[j]*M[j][i]for j in range(8))-T[i]**2/2-om[i])
        zero(sum(T[j]**2*M[j][i]for j in range(8))-T[i]**3/3-om[i]*interp(1,T[i]))
        zero(sum(om[j]*M[j][i]for j in range(8))-om[i]*interp(2,T[i]))
    B=[[M[j][i]*lam[i]/lam[j]for i in range(8)]for j in range(8)]
    if emit:print("true cost-three degree-three cofactor rows paid on all eight chronological donors")
    A,dec,q=old_exact(t0,x0,y0,hx,hy)
    A=[[x*rho for x in r]for r in A]
    A[-1]=[a+tap*v for a,v in zip(A[-1],q[0][:-1],strict=True)]
    dec=[[v/rho**j for v in row]for j,row in enumerate(dec)]
    def papply(v,x):return [pval(list(r),x)for r in zip(*v,strict=True)]
    def pI(v,x):return [I(list(r),x)for r in zip(*v,strict=True)]
    for s,i,v in zip(Sbad,(7,8,9,10),mu,strict=True):
        actual=[a-b for a,b in zip(pI(dec,s),A[i]+[Z]*(11-i),strict=True)]
        for a,b,c in zip(actual,*q,strict=True):zero(a-v[0]*b-v[1]*c)
    for i,x in enumerate(raw):
        R=[a-sum((B[i][j]*pval(list(c),raw[j])for j in range(i)),Z)+
           D[0][i]*q[0][k]+D[1][i]*q[1][k]
           for k,(a,c) in enumerate(zip(pI(dec,x),zip(*dec,strict=True),strict=True))]
        A.append(R+B[i][:i])
        zero(sum(A[-1])-x)
    b=[Z]*11
    for i,v in zip((0,7,8,9,10),b0,strict=True):b[i]=v
    b+=lam
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in a-b for a,b in zip(A[i],A[j]+[Z]*(i-j),strict=True))for i in range(19)for j in range(i))
    return A,b,dec,q,mu,Sbad,Q,T,d1

if __name__=="__main__":
    build(emit=True)
