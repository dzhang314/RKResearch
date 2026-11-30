#!/usr/bin/env python3
"""Stdlib-only finite algebra replay of every guarded late sixth-head transition."""
from fractions import Fraction as Q
from itertools import permutations
from math import comb, isqrt

D=[1,-27,225,-825,1485,-1287,429]
H=[0,14,-336,2520,-8400,13860,-11088,3432]
DEN=420
PRIMES=(1237,1361,202751,202987)
EXPECTED={
    1237:(509,770,1131,298,465,83,970,728),
    1361:(478,1129,1225,441,196,716,1288,449),
    202751:(167426,185746,182560,7447,107328,108786,82491,55224),
    202987:(137511,15352,15890,15111,159628,179102,46403,19990),
}



def legendre(n):
    return [(-1)**(n+k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]
assert [56*c for c in D]==[k*legendre(7)[k] for k in range(1,8)]
assert H==[a+b for a,b in zip(legendre(6)+[0],legendre(7))]

def lin(f,x):
    v=0
    for c in reversed(f):v=v*x+c
    return v

def conv(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

def integer_J(f,z):
    assert all(DEN%(i+1)==0 for i in range(len(f)))
    return lin([0]+[c*(DEN//(i+1)) for i,c in enumerate(f)],z)

def det_int(A):
    M=[r[:] for r in A]; n=len(M); sign=prev=1
    for j in range(n-1):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];sign=-sign
        piv=M[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                num=piv*M[i][k]-M[i][j]*M[j][k]
                assert num%prev==0
                M[i][k]=num//prev
            M[i][j]=0
        prev=piv
    return sign*M[-1][-1]

def det_mod(A,p):
    M=[[x%p for x in r] for r in A]; n=len(M); v=1
    for j in range(n):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];v=-v
        piv=M[j][j]; v=v*piv%p; inv=pow(piv,-1,p)
        for i in range(j+1,n):
            t=M[i][j]*inv%p
            for k in range(j+1,n):M[i][k]=(M[i][k]-t*M[j][k])%p
    return v%p

def tr(A):return [list(row) for row in zip(*A)]
def crt_col(A,k,v):return [row[:k]+[a]+row[k+1:] for row,a in zip(A,v)]
def trim(a):
    a=list(a)
    while a and a[-1]==0:a.pop()
    return a
def coeff(f,i):return f[i] if i<len(f) else 0

def div_z(f,a):
    q=[f[-1]]
    for c in reversed(f[1:-1]):q.append(c+a*q[-1])
    q.reverse()
    r=f[0]+a*q[0]
    assert [r-a*q[0]]+[q[i-1]-a*q[i] for i in range(1,len(q))]+[q[-1]]==f
    return q,r

def run(p):
    assert DEN%p and D[-1]%p and all(p%k for k in range(2,isqrt(p)+1))
    roots=[x for x in range(p) if lin(D,x)%p==0]
    assert len(roots)==6 and {0,1}.isdisjoint(roots)
    zbase=[0,1]
    groups=("Dlate","pencil_unit","cubic_guards","cubic_squarefree","fixed","one_head","half","two_head")
    counts={k:0 for k in groups}; products={k:1 for k in groups}
    def add(k,v):
        assert v%p!=0,(p,theta,A,k)
        counts[k]+=1;products[k]=products[k]*v%p
    def det(A):
        v=det_mod(A,p)
        assert v==det_int(A)%p
        return v
    def fpplus(f,g):return trim((coeff(f,i)+coeff(g,i))%p for i in range(max(len(f),len(g))))
    def fpscale(f,k):return trim(c*k%p for c in f)
    def fpmul(f,g):return trim(c%p for c in conv(f,g)) if f and g else []
    def fpdiv(f,g):
        assert g and g[-1]==1
        h=[a%p for a in f];q=[0]*max(0,len(h)-len(g)+1)
        for i in range(len(q)-1,-1,-1):
            q[i]=h[i+len(g)-1]
            for k,b in enumerate(g):h[i+k]=(h[i+k]-q[i]*b)%p
        return trim(q),trim(h)
    def fpeval(f,x):return lin(f,x)%p
    def J(f,z):return integer_J(f,z)*pow(DEN,-1,p)%p
    for theta,A in permutations(roots,2):
        rhos=[r for r in roots if r not in (theta,A)]
        ha,ht=fpeval(H,A),fpeval(H,theta)
        assert ha and ht
        r=ht*pow(ha,-1,p)%p
        at=[];aa=[]
        for k in rhos:
            q,rem=div_z([0]+D,k)
            assert not rem%p and fpeval(q,k)
            den=pow(fpeval(q,k),-1,p)
            aa.append(J(q,A)*den%p)
            at.append(J(q,theta)*den%p)
        rt=[k*(u-r*v)%p for k,u,v in zip(rhos,at,aa)]
        cols=[at,aa,rt]
        Uvalues=[(-1)**j*det([row[:j]+row[j+1:] for row in cols])%p for j in range(4)]
        assert all(Uvalues)
        def DL(z):
            return det([aa,[k*v for k,v in zip(rhos,aa)],
                        [(k-z)*u for k,u in zip(rhos,at)],
                        [(k-z)*u for k,u in zip(rhos,rt)]])
        d0=DL(0); dp=DL(1);dm=DL(-1)
        d1=(dp-dm)*pow(2,-1,p)%p;d2=(dp+dm-2*d0)*pow(2,-1,p)%p
        for v in (d0,DL(A),DL(theta),d1*d1-4*d0*d2,d2):add("Dlate",v)
        d0,d1=d0*pow(d2,-1,p)%p,d1*pow(d2,-1,p)%p
        P0,res=fpdiv(D,conv([-theta,1],[-A,1]))
        assert not res and P0[-1]==429
        Pbar=fpscale(P0,pow(429,-1,p))
        U=[]
        for k,u in zip(rhos,Uvalues):
            w,rem=fpdiv(Pbar,[-k,1])
            assert not rem and fpeval(w,k)
            U=fpplus(U,fpscale(w,u*pow(fpeval(w,k),-1,p)))
        for xi in (0,A):
            xt=fpeval(U,theta)*pow(fpeval(Pbar,theta),-1,p)%p
            xc=fpeval(U,xi)*pow(fpeval(Pbar,xi),-1,p)%p
            slope=(xc-xt)*pow((xi-theta)%p,-1,p)%p
            ptemp=fpplus(U,fpscale(fpmul(Pbar,[xt-slope*theta,slope]),-1))
            T3,rem=fpdiv(ptemp,conv([-theta,1],[-xi,1]))
            assert not rem and len(T3)<=4

            # Coefficient algebra C=F_p[Z]/(Z^2+d1 Z+d0).
            CZ=(0,0); CO=(1,0); Z=(0,1)
            def cc(a):return (a%p,0)
            def ca(a,b):return ((a[0]+b[0])%p,(a[1]+b[1])%p)
            def cs(a,s):return (a[0]*s%p,a[1]*s%p)
            def cm(a,b):
                z=a[1]*b[1]
                return ((a[0]*b[0]-z*d0)%p,(a[0]*b[1]+a[1]*b[0]-z*d1)%p)
            def cn(a):return (a[0]*(a[0]-d1*a[1])+d0*a[1]**2)%p
            def ci(a):
                b=((a[0]-d1*a[1])%p,(-a[1])%p)
                inv=cs(b,pow(cn(a),-1,p))
                assert cm(a,inv)==CO
                return inv
            def ceval(f,z):
                out=CZ
                for a in reversed(f):out=ca(cm(out,z),a)
                return out
            TZ=ceval(list(map(cc,T3)),Z)
            PZ=ceval(list(map(cc,Pbar)),Z)
            add("pencil_unit",cn(TZ));add("pencil_unit",cn(PZ))
            lam=cm(cs(PZ,-1),ci(TZ))

            # Cubic over C, with its three roots representing earlier moving clocks.
            Q4=[ca(cc(coeff(Pbar,i)),cm(lam,cc(coeff(T3,i)))) for i in range(5)]
            assert Q4[-1]==CO
            R=[CO,CZ,CZ,CZ][::-1]
            for j in range(2,-1,-1):R[j]=ca(Q4[j+1],cm(Z,R[j+1]))
            assert ca(Q4[0],cm(Z,R[0]))==CZ
            for v in (CZ,cc(theta),cc(A),Z):add("cubic_guards",cn(ceval(R,v)))

            # B=C[X]/R_3(X) is rank six over F_p.
            B0=(CZ,CZ,CZ); B1=(CO,CZ,CZ); X=(CZ,CO,CZ)
            def ba(a,b):return tuple(ca(a[i],b[i]) for i in range(3))
            def bs(a,k):return tuple(cm(x,k) for x in a)
            def bm(a,b):
                z=[CZ]*5
                for i,x in enumerate(a):
                    for j,y in enumerate(b):z[i+j]=ca(z[i+j],cm(x,y))
                for i in (4,3):
                    for j in range(3):
                        z[i-3+j]=ca(z[i-3+j],cs(cm(z[i],R[j]),-1))
                return tuple(z[:3])
            def bpow(a,k):
                b=B1
                for _ in range(k):b=bm(a,b)
                return b
            def beval(f,a):
                out=B0
                for w in reversed(f):out=ba(bm(out,a),bs(B1,w))
                return out
            def bnorm(a):
                A=[]
                for g in (B1,X,bpow(X,2)):
                    for z in (CO,Z):
                        A.append([q for x in bm(a,bs(g,z)) for q in x])
                return det(tr(A))
            add("cubic_squarefree",bnorm((R[1],cs(R[2],2),cc(3))))
            cP0=list(map(cc,P0))
            fixed=[theta]+([xi] if xi else [])
            for v in fixed:
                Y=bs(B1,cc(v))
                def term(xx,yy):return bm(bm(bpow(xx,3),ba(bs(yy,cc(2)),bs(xx,cc(-1)))),beval(cP0,yy))
                right=ba(term(Y,X),bs(term(X,Y),cc(-1)))
                add("one_head",bnorm(right));add("one_head",bnorm(bs(right,cc(-1))))
            add("half",bnorm((cc(theta),cc(-2),CZ)))
            if xi:
                for x,y in ((theta,xi),(xi,theta)):
                    add("fixed",x**3*(2*y-x)*fpeval(P0,y)-y**3*(2*x-y)*fpeval(P0,x))
                add("fixed",theta-2*xi)
            # For a second distinct moving root, adjoin Y via the cubic divided difference.
            D0=ba(ba(bm(X,X),bs(X,R[2])),bs(B1,R[1]))
            D1=ba(X,bs(B1,R[2]))
            XX=(X,B0);YY=(B0,B1);OO=(B1,B0);ZZ=(B0,B0)
            def ea(a,b):return (ba(a[0],b[0]),ba(a[1],b[1]))
            def es(a,c):return (bs(a[0],c),bs(a[1],c))
            def em(a,b):
                t=bm(a[1],b[1])
                return (ba(bm(a[0],b[0]),bs(bm(t,D0),cc(-1))),
                        ba(ba(bm(a[0],b[1]),bm(a[1],b[0])),bs(bm(t,D1),cc(-1))))
            def epow(a,k):
                out=OO
                for _ in range(k):out=em(out,a)
                return out
            def eeval(f,a):
                out=ZZ
                for c in reversed(f):out=ea(em(out,a),es(OO,c))
                return out
            def eterm(x,y):return em(em(epow(x,3),ea(es(y,cc(2)),es(x,cc(-1)))),eeval(cP0,y))
            v,w=ea(eterm(XX,YY),es(eterm(YY,XX),cc(-1)))
            n=ba(bm(v,ba(v,bs(bm(w,D1),cc(-1)))),bm(bm(w,w),D0))
            add("two_head",bnorm(n))
    assert list(counts.values())==[150,120,240,60,90,180,60,60]
    out=tuple(products.values())
    assert out==EXPECTED[p]
    print(f"{p}: grouped products {out}; {sum(counts.values())} exact nonzero guards.")
for p in PRIMES:run(p)
print("Stdlib finite quotient arithmetic and integer/modular multiplication determinants agree.")
