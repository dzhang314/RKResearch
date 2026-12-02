"""Algebraic circuit with literal causal/Vandermonde inputs; no iterative solver."""
from fractions import Fraction as Q
from itertools import zip_longest
from math import prod
# Exact monic Jacobi coefficients for X(1-X); computed by finite rational Gram.
def jack(n):
    m=lambda j:Q(1,(j+2)*(j+3))
    a=[[m(i+j)for j in range(n)]+[-m(i+n)]for i in range(n)]
    for k in range(n):
        p=a[k][k]
        assert p
        a[k]=[v/p for v in a[k]]
        for j in range(n):
            if j!=k:
                a[j]=[u-a[j][k]*v for u,v in zip(a[j],a[k])]
    out=[a[k][-1] for k in range(n)]+[Q(1)]
    assert all(sum(v*m(i+j)for j,v in enumerate(out))==0 for i in range(n))
    return out
J=list(map(jack,(7,6,5)))
def rsum(ps,zero):
    return sum(ps,zero)
def pai(p,q):
    return [a+b for a,b in zip_longest(p,q,fillvalue=0)]
def pm(p,a):
    return [a*x for x in p]
def psub(p,q):
    return pai(p,pm(q,-1))
def pp(p,q):
    e=[0]*(len(p)+len(q)-1)
    for j,a in enumerate(p):
        for k,b in enumerate(q):e[j+k]+=a*b
    return e
def pe(p,x):
    v=0
    for a in p[::-1]:v=v*x+a
    return v
def pd(p,q):
    n,m=len(p)-1,len(q)-1
    assert n>=m
    st=p[:];out=[0]*(n-m+1)
    for j in range(n-m,-1,-1):
        out[j]=st[j+m]
        for k in range(m):st[j+k]-=out[j]*q[k]
    return out,st[:m]
def hull(z):
    p=[1]
    for a in z:p=pp(p,[-a,1])
    return p
def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))
def lag(z):
    rr=[]
    for j,x in enumerate(z):
        L=hull(z[:j]+z[j+1:])
        d=pe(L,x)
        rr.append([p/d for p in L])
    return rr
def fit(w,z):
    p=[0]*len(z)
    for q,v in zip(lag(z),w):p=pai(p,pm(q,v))
    return p
def row(ts,ys):
    assert len(ts)==len(ys)
    return [dot(L,ts)for L in lag(ys)]
def low(r,u,v,a,b):
    o=a*0+1;z=a*0
    ys=[z,o,r,u,v]; gs=[z,o/6,a,b,z]
    C=[[z],[o/2,o/2]]
    ps=[[z],[z],[o]]
    def er(i,j):
        return (dot(C[i],[y**j for y in ys[:i+1]])-ys[i]**(j+1)/(j+1))/gs[i]
    def ac(i,k):
        return dot(C[i],[y**k*g for y,g in zip(ys[:i+1],gs[:i+1])])/gs[i]
    def get(i):
        y,g=ys[i],gs[i]
        return row([y**(j+1)/(j+1)+g*pe(ps[j],y)for j in range(i+1)],ys[:i+1])
    C.append(get(2))
    ps.append(fit([er(i,3)for i in range(1,3)],ys[1:3]))
    H=fit([ac(i,0)for i in range(1,3)],ys[1:3])
    C.append(get(3))
    A0=dot(C[3],gs[:4])-b*pe(H,u)
    ps.append(fit([er(i,4)for i in range(1,4)],ys[1:4]))
    S=fit([ac(i,1)for i in range(1,4)],ys[1:4])
    base=get(4)
    ef=row([pe(p,v)for p in ps],ys)
    f=[g*(y-v)for g,y in zip(gs,ys)]
    pivot=dot(ef,f)-pe(S,v)+v*pe(H,v)
    d=-dot(base,f)/pivot
    gs[-1]=d
    C.append([p+d*q for p,q in zip(base,ef)])
    A1=dot(C[4],gs)-d*pe(H,v)
    return [A0,A1],ys,gs,C,ps,H,S,pivot
def jac(ys,gs,eta,b):
    one=eta*0+1
    Jj=[[one*x.numerator/x.denominator for x in q]for q in J]
    A=[[pe(p,b)for p in Jj]]
    for y,g in zip(ys[2:],gs[2:]):
        x=eta*y
        A.append([(eta-b)*pe(p,x)-6*g/y*(x-b)*pe(p,eta)for p in Jj])
    x,d,e=A[0];y,f,g=A[1]
    pivot=d*g-e*f
    al=(e*y-x*g)/pivot;be=(f*x-d*y)/pivot
    rr=[u+al*v+be*w for u,v,w in A[2:]]
    F7=pai(Jj[0],pai(pm(Jj[1],al),pm(Jj[2],be)))
    m,R=pd(F7,[-b,one])
    G=([one*0]+[u*eta**j/(6*pe(m,eta))for j,u in enumerate(m)])
    return rr,G,m,F7,al,be,pivot
def polyTs(G,ps):
    one=G[-1]*0+1
    return [pai([0]*(k+1)+[one/(k+1)],pp(G,p))for k,p in enumerate(ps)]
def dets(ys,T,G,V):
    H=hull(ys);n=len(ys)
    C=lambda p:rsump([pm(q,a)for q,a in zip(T,p)])
    qr=[pd([0]*j+G,H)for j in range(len(V))]
    A=[psub(pp(G,v),C(rr))for (q,rr),v in zip(qr,V)]
    ks=[pd(psub(pp(qr[0][0],A[j]),pp(qr[j][0],A[0])),H)for j in range(1,len(V))]
    return ks,qr,A,C,H
def rsump(l):
    p=[0]
    for q in l:p=pai(p,q)
    return p
def extend(ys,A,T,G,V,t):
    ks,qr,e,C,H=dets(ys,T,G,V)
    Tnew=pe(e[0],t)/pe(qr[0][0],t)-pe(C(H[:-1]),t)
    k=len(ys)
    zs=[*ys,t]
    ns=zs[1:]
    def sf(j):
        raw=dot(A[j],[x**k for x in ys[:j+1]]) if j<k else Tnew
        return (raw-zs[j]**(k+1)/(k+1))/pe(G,zs[j])
    pnew=fit([sf(j)for j in range(1,k+1)],ns)
    tnext=pai([0]*(k+1)+[(t*0+1)/(k+1)],pp(G,pnew))
    ts=[*T,tnext]
    a=[*A,row([pe(f,t)for f in ts],zs)]
    v=[pe(q,t)for q,_ in ks]
    return v,zs,a,ts,pe(qr[0][0],t),ks,qr,e,C,H
def evaluate(a,b0,eta,b,t6,t7,v,r,u,extra=False):
    rr,ys,gs,A,ps,H,S,p=low(r,u,v,a,b0)
    ss,G,m,F,alpha,beta,q=jac(ys,gs,eta,b)
    T=polyTs(G,ps)
    f1,ys,A,T,l1,*d1=extend(ys,A,T,G,[H,S],t6)
    Q2=fit([dot(w,[pe(G,y)*y*y for y in ys[:i+1]])/pe(G,ys[i])for i,w in enumerate(A)if i],ys[1:])
    ks,qr,ea,C,H6=dets(ys,T,G,[H,S,Q2])
    f2=[pe(f,t7)for f,_ in ks]
    ret=[*rr,*ss,*f1,*f2]
    if extra:return ret,dict(ys=ys,A=A,T=T,G=G,m=m,F=F,H=H,S=S,Q2=Q2,K7=ks,
        pivots=[p,q,l1,pe(qr[0][0],t7)],a=a,b0=b0,b=b,eta=eta,alpha=alpha,beta=beta,v=v,r=r,u=u)
    return ret
