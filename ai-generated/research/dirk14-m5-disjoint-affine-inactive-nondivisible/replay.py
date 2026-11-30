#!/usr/bin/env python3
"""Independent scalar two-cut replay including the affine inactive six-head linear norm, affine six-head second norm."""
from math import comb,isqrt
try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat=None

D=[1,-27,225,-825,1485,-1287,429]
PRIMES=(1361,202751,202987)
EXPECTED={1361:[526,954,661,1335,113,318], 202751:[137080,17022,57197,74102,160173,93671], 202987:[95344,21689,32326,178719,24223,15417]}
def leg(n,i):
    return (-1)**(n+i)*comb(n,i)*comb(n+i,i) if i<=n else 0
H=[leg(6,i)+leg(7,i) for i in range(8)]

def bareiss(A):
    a=[row[:] for row in A]
    den,sign=1,1
    for j in range(len(A)-1):
        k=next((k for k in range(j,len(A)) if a[k][j]!=0),None)
        if k is None:
            return 0
        if k!=j:
            a[j],a[k]=a[k],a[j]
            sign=-sign
        piv=a[j][j]
        for i in range(j+1,len(A)):
            for k in range(j+1,len(A)):
                a[i][k],rest=divmod(a[i][k]*piv-a[i][j]*a[j][k],den)
                assert rest==0
            a[i][j]=0
        den=piv
    return sign*a[-1][-1]

def run(p):
    assert p>8 and all(p%j for j in range(2,isqrt(p)+1))
    assert D[-1]%p!=0
    def inv(x):
        assert x%p!=0
        return pow(x%p,-1,p)
    def trim(f):
        f=[x%p for x in f]
        while f and f[-1]==0:
            f.pop()
        return f
    def ev(f,x):
        ans=0
        for z in f[::-1]:
            ans=(ans*x+z)%p
        return ans
    def add(a,b):
        r=[0]*max(len(a),len(b))
        for i,x in enumerate(a):r[i]+=x
        for i,x in enumerate(b):r[i]+=x
        return trim(r)
    def scale(f,r):
        return trim([r*x for x in f])
    def mul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): r[i+j]+=x*y
        return trim(r)
    def hull(xs):
        f=[1]
        for r in xs:f=mul(f,[-r,1])
        return f
    def rem(a,b):
        a,b=trim(a),trim(b)
        assert b
        while len(a)>=len(b):
            a=add(a,[0]*(len(a)-len(b))+scale(b,-a[-1]*inv(b[-1])))
        return a
    def gcd(a,b):
        while b:a,b=b,rem(a,b)
        return scale(a,inv(a[-1]))
    def fit(xs,vs):
        f=[]
        assert len(xs)==len(vs) and len(set(xs))==len(xs)
        for r,v in zip(xs,vs):
            g=hull(t for t in xs if t!=r)
            f=add(f,scale(g,v*inv(ev(g,r))))
        assert all(ev(f,r)==v%p for r,v in zip(xs,vs))
        return f
    def integ(f,x,k=0):
        return sum(v*pow(x,j+k+1,p)*inv(j+k+1) for j,v in enumerate(f))%p
    def det(M):
        b=[[x%p for x in row] for row in M]
        a=[row[:] for row in b]
        tr=1
        for j in range(len(M)):
            k=next((k for k in range(j,len(M)) if a[k][j]!=0),None)
            if k is None:
                tr=0
                break
            if k!=j:
                a[j],a[k]=a[k],a[j]
                tr=-tr
            piv=a[j][j]
            tr=tr*piv%p
            for i in range(j+1,len(M)):
                rho=a[i][j]*inv(piv)%p
                for t in range(j,len(M)):
                    a[i][t]=(a[i][t]-rho*a[j][t])%p
        tr%=p
        z=bareiss(b)
        assert z%p==tr
        if fmpz_mat is not None:
            assert int(fmpz_mat(b).det())==z
        return tr
    def columns(a,n):
        return [[col[i] if i<len(col) else 0 for col in a] for i in range(n)]

    roots=[x for x in range(p) if ev(D,x)==0]
    assert len(roots)==6 and not {0,1}.intersection(roots)
    assert scale(hull(roots),D[-1])==trim(D)
    grid=(0,1,*roots)
    beta={}
    for x in grid:
        poly=hull(r for r in grid if r!=x)
        beta[x]=integ(poly,1)*inv(ev(poly,x))%p
        assert beta[x]!=0

    prod=[1,1,1,1,1,1]
    for a in roots:
        xs=tuple(r for r in roots if r!=a)
        P=hull(xs)
        PP=[i*P[i]%p for i in range(1,len(P))]
        P1=mul([1,-1],P)
        T={r:integ(P,r,1) for r in roots}
        S={r:(integ(P1,1)-integ(P1,r))%p for r in xs}
        Hs={r:ev(H,r) for r in roots}
        assert ev(P,0)!=0 and ev(P,a)!=0
        assert all(T[r]!=0 and Hs[r]!=0 for r in roots)
        assert all(S[r]!=0 and ev(PP,r)!=0 for r in xs)

        rank=det([[Hs[r],r*Hs[r],T[r],r*T[r],r*r*T[r]] for r in xs])
        assert rank!=0
        F=fit(xs,[-beta[r]*ev(PP,r)*S[r]*T[r] for r in xs])
        assert len(F)==5 and F[-1]!=0 and all(ev(F,r)!=0 for r in xs)
        sig=[sum(pow(r,i,p)*Hs[r]*inv(T[r]*ev(PP,r)) for r in xs)%p
             for i in range(3)]
        assert sig[0]!=0
        def v_at(u):
            return -(sig[1]*u+sig[2])*inv(sig[0])%p
        def remainder_pair(u):
            v=v_at(u)
            f0,f1,f2,f3,f4=F
            out=[f0-f2*v+f3*u*v+f4*(v*v-u*u*v),
                 f1-f2*u+f3*(u*u-v)+f4*(-u**3+2*u*v)]
            assert trim(out)==rem(F,[v,u,1])
            return out
        four=tuple(range(4))
        R=[fit(four,[remainder_pair(u)[i]%p for u in four]) for i in range(2)]
        assert len(R[0])==len(R[1])==4 and gcd(R[0],R[1])==[1]
        assert all(ev(R[i],4)==remainder_pair(4)[i]%p for i in range(2))
        fac=det(columns([[0]*j+f for f in R for j in range(3)],6))
        assert fac!=0
        def zeta(u):
            K=fit(xs,[(r-u)*T[r]*inv(ev(F,r))%p for r in xs])
            return (ev(K,a)-ev(K,0)*ev(P,a)*inv(ev(P,0)))%p
        Z=fit((0,1),[zeta(0),zeta(1)])
        assert Z and ev(Z,2)==zeta(2) and gcd(F,Z)==[1]
        znorm=det(columns([rem([0]*j+Z,F) for j in range(4)],4))
        assert znorm!=0
        def divide(a,b):
            a,b=trim(a),trim(b)
            q=[0]*max(0,len(a)-len(b)+1)
            while len(a)>=len(b):
                j=len(a)-len(b)
                q[j]=a[-1]*inv(b[-1])%p
                a=add(a,[0]*j+scale(b,-q[j]))
            assert not a
            return trim(q)
        def R_at(u):
            K=fit(xs,[(r-u)*T[r]*inv(ev(F,r))%p for r in xs])
            Zx=add(K,scale(P,-ev(K,0)*inv(ev(P,0))))
            z=ev(Zx,a)
            n=a*ev(K,a)%p
            Rx=add(scale([0]+K,z),scale(Zx,-n))
            assert ev(Rx,0)==0 and ev(Rx,a)==0
            return Rx
        numerator=[]
        for r in xs:
            G_r=divide(add(F,[-ev(F,r)]),[-r,1])
            # J[R_u](r) has degree at most 2 in the fixed parameter u.
            Ju=fit((0,1,2),[integ(R_at(u),r) for u in range(3)])
            assert ev(Ju,3)==integ(R_at(3),r)
            numerator=add(numerator,scale(mul(G_r,Ju),inv(T[r]*ev(PP,r))))
        witness=rem(numerator,F)
        assert len(witness)==4 and gcd(F,witness)==[1]
        extra=det(columns([rem([0]*j+witness,F) for j in range(4)],4))
        assert extra!=0
        for i,val in enumerate((rank,F[-1],sig[0],fac,znorm,extra)):
            prod[i]=prod[i]*val%p
    assert prod==EXPECTED[p]
    print(f"{p}: split {roots}; six exact tuples; products {prod}")

if __name__=="__main__":
    print("Ordered certificate: rank, quartic lead, sigma0, quadratic-factor resultant, six-head linear and second norms.")
    print("Modular + integer Bareiss + Euclid" +
          (" + FLINT" if fmpz_mat is not None else " (optional FLINT absent)"))
    for p in PRIMES:
        run(p)
