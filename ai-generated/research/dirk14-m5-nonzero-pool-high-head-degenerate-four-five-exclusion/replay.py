#!/usr/bin/env python3
"""Independent exact arithmetic for the four-clock formula and 30 five-clock charts."""
from fractions import Fraction as Q
from itertools import permutations
from math import comb, isqrt
try:
    from flint import nmod_mat, nmod_poly
except ImportError:
    nmod_mat=nmod_poly=None

D=[1,-27,225,-825,1485,-1287,429]
H=[0,14,-336,2520,-8400,13860,-11088,3432]
DEN=840
PRIMES=(1237,1361,202751,202987)
EXPECTED={
    1237:(1205,457,741,86,300,457,622,322,932),
    1361:(1192,1278,222,512,326,1156,1042,225,1053),
    202751:(69227,188653,51923,6651,13885,72440,170363,170332,147829),
    202987:(195793,133997,56123,191944,55809,105997,165100,61868,171951),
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

def run(p):
    assert DEN%p and D[-1]%p and all(p%k for k in range(2,isqrt(p)+1))
    roots=[x for x in range(p) if lin(D,x)%p==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    invden=pow(DEN,-1,p)
    counts={k:0 for k in ("H8","matrix","squarefree","no_collision","fixed_head",
                           "fixed_clean","one_head","one_clean","two_head")}
    products={k:1 for k in counts}
    def remember(k,v):
        assert v%p!=0,(p,k,t,a)
        counts[k]+=1;products[k]=products[k]*v%p
    def det(A):
        v=det_mod(A,p)
        assert v==det_int(A)%p
        if nmod_mat is not None:assert v==int(nmod_mat(A,p).det())
        return v
    def plus(f,g):return trim((coeff(f,i)+coeff(g,i))%p for i in range(max(len(f),len(g))))
    def scale(f,a):return trim(c*a%p for c in f)
    def mul(f,g):
        return trim(c%p for c in conv(f,g)) if f and g else []
    def ev(f,x):return lin(f,x)%p
    def j(f,z):
        return sum(c*pow(z,i+1,p)*pow(i+1,-1,p) for i,c in enumerate(f))%p
    def div(f,g):
        assert g and g[-1]==1
        h=[c%p for c in f];q=[0]*max(0,len(h)-len(g)+1)
        for i in range(len(q)-1,-1,-1):
            q[i]=h[i+len(g)-1]
            for k,b in enumerate(g):h[i+k]=(h[i+k]-q[i]*b)%p
        return trim(q),trim(h)
    def rem(f,g):return div(f,g)[1]
    X=[0,1]
    for t in roots:remember("H8",ev(H,t))
    for t,a in permutations(roots,2):
        h=conv(conv(X,[-t,1]),[-a,1])
        h8t=lin(H,t);h8a=lin(H,a)
        old=[];new=[]
        for k in range(4):
            p0=[0]*k+h; p1=[0]+p0
            old.append([integer_J(p0,t),integer_J(p0,a),
                        h8a*integer_J(p1,t)-h8t*integer_J(p1,a)])
            new.append([j(p0,t),j(p0,a),(ev(H,a)*j(p1,t)-ev(H,t)*j(p1,a))%p])
        assert [[v*invden%p for v in row] for row in old]==new
        A,B=tr(new[:3]),[-c%p for c in new[3]]
        Ai,Bi=tr(old[:3]),[-c for c in old[3]]
        delta=det(A)
        assert det_int(Ai)%p==delta*pow(DEN,3,p)%p
        remember("matrix",delta)
        co=[det(crt_col(A,k,B))*pow(delta,-1,p)%p for k in range(3)]
        assert all(det_int(crt_col(Ai,k,Bi))%p==co[k]*det_int(Ai)%p for k in range(3))
        assert all(sum(A[i][j]*co[j] for j in range(3))%p==B[i] for i in range(3))
        R=co+[1]
        if nmod_poly is not None:
            PP=lambda f:nmod_poly(f,p)
            hp=PP(h);xp=PP(X);Hn=PP(H)
            cols=[]
            for k in range(4):
                f=hp*xp**k
                cols.append([int(f.integral()(t)),int(f.integral()(a)),
                             int(Hn(a)*(f*xp).integral()(t)-Hn(t)*(f*xp).integral()(a))])
            assert cols==new
            assert list(map(int,(nmod_mat(A,p).inv()*nmod_mat([[b] for b in B],p)).entries()))==co
        P0,res=div(D,conv([-t,1],[-a,1]))
        assert not res and len(P0)==5
        def norm(f):
            columns=[rem([0]*i+f,R) for i in range(3)]
            A=[list(coeff(c,i) for c in columns) for i in range(3)]
            v=det(A)
            if nmod_poly is not None:
                q0,fr=PP(R),PP(f)
                assert (fr.gcd(q0).degree()==0)==(v!=0)
                assert A==[list(int((fr*xp**j%q0)[i]) for j in range(3)) for i in range(3)]
            return v
        remember("squarefree",norm([co[1],2*co[2],3]))
        for c in (0,t,a):remember("no_collision",ev(R,c))
        def low_rel(x,y):return x**3*(2*y-x)*ev(P0,y)-y**3*(2*x-y)*ev(P0,x)
        for x,y in permutations((t,a),2):
            remember("fixed_head",low_rel(x,y))
            remember("fixed_clean",y-2*x)
        for c in (t,a):
            cto=plus(mul(scale(plus(scale(X,2),[-c]),c**3),P0),
                     scale([0]*3+plus([2*c],scale(X,-1)),-ev(P0,c)))
            toc=scale(cto,-1)
            remember("one_head",norm(cto));remember("one_head",norm(toc))
            remember("one_clean",norm([c,-2]))
        # F_p[X,Y]/(R_3(X),Y^2 + (X+r2)Y + X^2+r2 X+r1).
        D0=[co[1],co[2],1];D1=[co[2],1]
        XX=(X,[]); YY=([],[1]);one=([1],[]);zero=([],[])
        def aplus(a,b):return (plus(a[0],b[0]),plus(a[1],b[1]))
        def ascale(a,c):return (scale(a[0],c),scale(a[1],c))
        def amul(a,b):
            d=mul(a[1],b[1])
            return (rem(plus(mul(a[0],b[0]),scale(mul(d,D0),-1)),R),
                    rem(plus(plus(mul(a[0],b[1]),mul(a[1],b[0])),scale(mul(d,D1),-1)),R))
        def evalalg(f,z):
            out=zero
            for c in reversed(f):out=aplus(amul(out,z),ascale(one,c))
            return out
        def cube(z):return amul(z,amul(z,z))
        term=lambda x,y:amul(amul(cube(x),aplus(ascale(y,2),ascale(x,-1))),evalalg(P0,y))
        rel=aplus(term(XX,YY),ascale(term(YY,XX),-1))
        basis=[([0]*i+[1],[]) for i in range(3)]+[([],[0]*i+[1]) for i in range(3)]
        cols=[[coeff(f,i) for f in amul(rel,e) for i in range(3)] for e in basis]
        if nmod_poly is not None:
            q0=PP(R);d0=PP(D0);d1=PP(D1)
            x,y=(xp,PP([])),(PP([]),PP([1]))
            def fa(a,b):return ((a[0]+b[0])%q0,(a[1]+b[1])%q0)
            def fs(a,c):return (c*a[0],c*a[1])
            def fm(a,b):
                z=a[1]*b[1]
                return ((a[0]*b[0]-z*d0)%q0,(a[0]*b[1]+a[1]*b[0]-z*d1)%q0)
            def fe(f,z):
                out=(PP([]),PP([]))
                for c in reversed(f):out=fa(fm(out,z),(PP([c]),PP([])))
                return out
            def ft(x,y):return fm(fm(fm(x,fm(x,x)),fa(fs(y,2),fs(x,-1))),fe(P0,y))
            frel=fa(ft(x,y),fs(ft(y,x),-1))
            assert cols==[[int(f[i]) for f in fm(frel,(PP(e[0]),PP(e[1]))) for i in range(3)] for e in basis]
        remember("two_head",det(tr(cols)))
    assert list(counts.values())==[6,30,30,90,60,60,120,60,30]
    out=tuple(products.values())
    assert out==EXPECTED[p]
    print(f"{p}: grouped products {out}; all {sum(counts.values())} guards independently nonzero.")
    return out

n4=0
for R in [Q(-2),Q(-1,2),Q(1,7),Q(2,5),Q(1,2),Q(2,3),Q(3,2),Q(2)]:
    d=5*R*R-5*R+1
    S=(35*R*R-37*R+8)/(7*d);T=(7*R*R-8*R+2)/(7*d)
    f=conv(conv([0,1],[-1,1]),conv([-R,1],[T,-S,1]))
    assert integer_J(f,1)==integer_J([0]+f,1)==0
    assert integer_J(f,R)/DEN==-R**3*(R-1)**3*(7*R*R-7*R+2)/(42*d)!=0
    n4+=1
print(f"Analytic four-clock formula agrees with independent literal rational integration on {n4} guarded examples.")
for p in PRIMES:run(p)
print("Cleared integer/Horner/Bareiss agrees with independent modular path"
      + (" and FLINT calculations." if nmod_poly is not None else "."))
