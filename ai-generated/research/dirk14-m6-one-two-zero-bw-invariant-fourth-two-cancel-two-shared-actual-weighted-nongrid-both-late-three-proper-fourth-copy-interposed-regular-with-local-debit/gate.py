#!/usr/bin/env python3
"""Complete exact residue sieve for the true regular fourth-copy interposition."""
from hashlib import sha256
from itertools import permutations
from json import dumps,loads
from math import prod,isqrt
from os import environ,pathsep
from pathlib import Path
from sys import argv
from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(t.split('\t') for t in (here/'PINNED.tsv').read_text().splitlines()[1:])
def loc(s):
    n,d=next((n,d) for n,d in pins.items() if n.endswith(s))
    return next(r/n for r in roots if (r/n/'SHA256SUMS').is_file() and
                sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==d)
tab=loads((loc('-fourth-local-norm-with-debit')/'coeffs.json').read_text())
SB=loads((loc('-fourth-copy-interposed-basepoint-local-debit-repair')/'base-cubic.json').read_text())
source=(loc('-fourth-copy-no-prior-clock-locus')/'formal.py').read_text()
bb=source[source.index('class Rat:'):source.index('\nP=Rat(1);')]
assert bb.count('a=d.leading_coefficient()')==bb.count('self.n,self.d=n/a,d/a')==1
bb=bb.replace('a=d.leading_coefficient()','a=pow(int(d.leading_coefficient()),-1,p)').replace(
    'self.n,self.d=n/a,d/a','self.n,self.d=n*a,d*a')
exec(bb)

def standard(b0,c0):
    U,V,z,x=map(Rat,C.gens());a,b,c=map(Rat,(1,b0,c0))

    ts=(a,b,c); T4=ts+(z,); e=a/6
    T0=(b**3/6-U)/(b-1); de=b/2-T0/b
    L4=lambda r:fit(ts[:2],(3*a/2,a+b+b**3*(b-2)/(12*U)),r)
    H=lambda r:fit(ts[:2],(a/2,de+T0*e/U),r)
    Y=row(ts,(c*c/2,c**3/3+V,c**4/4+V*L4(c))); D=(e,U,V)
    F=sum(y*d for y,d in zip(Y,D))-V*H(c)
    L5=lambda r:fit(ts,(9*a/5,(T0+de*b**4-b**5/5)/U,(sum(t**4*w for t,w in zip(ts,Y))-c**5/5)/V),r)
    K1=lambda r:fit(ts,(a/2,(T0*e+de*b*U)/U,sum(t*w*d for t,w,d in zip(ts,Y,D))/V),r)
    g=lambda x:row(T4,(Rat(0),Rat(1),L4(x),L5(x)))
    m=row(T4,(z*z/2,z**3/3,z**4/4,z**5/5))
    M0=sum(d*(t-z)*w for d,t,w in zip(D,ts,m))
    B1=sum(d*(t-z)*w for d,t,w in zip(D,ts,g(z)))-(K1(z)-z*H(z))
    W=-M0/B1
    B=K1(x)-x*H(x)-sum(d*(t-x)*w for d,t,w in zip(D+(W,),T4,g(x)))
    qt=poly_hull(T4)
    Q=fit(ts,tuple(-av(qt,t)/(d*(t-z)) for t,d in zip(ts,D)),x)
    def k2(t):
        zero=Rat(0)
        rr=((a/2,zero,zero),(T0,de,zero),Y)
        vals=tuple(sum(q*q*w*d for q,w,d in zip(ts,r0,D))/dd for r0,dd in zip(rr,D))
        return fit(ts,vals,t)
    K2_z=(z+x)*K1(z)-z*x*H(z)+sum(d*(t-z)*(t-x)*w for d,t,w in zip(D,ts,g(z)))
    K2_x=x*K1(x)+sum(t*(t-x)*w*d for t,w,d in zip(T4,g(x),D+(W,)))
    QH=(k2(x)-K2_x)*prod(z-t for t in ts)+(K2_z-k2(z))*prod(x-t for t in ts)
    delta=(z-a)*(z-b)*(z-c)
    Dv=U*V*B1
    P,Qf,R=Q*U*V*delta,B*Dv*U*V*delta,QH*Dv*U*V
    assert P.d.degrees()==Qf.d.degrees()==R.d.degrees()==(0,0,0,0)
    return P.n,Qf.n,R.n

def inv(v):return pow(v%p,-1,p)
def gaussian(ts,rhs):
    mat=[[pow(t,k,p) for t in ts]+[rhs[k-1]] for k in range(1,len(ts)+1)]
    for i in range(len(ts)):
        d=inv(mat[i][i])
        mat[i]=[x*d if j+1==len(mat[i]) else x*d%p for j,x in enumerate(mat[i])]
        for j in range(len(ts)):
            if i==j:continue
            m=mat[j][i]
            mat[j]=[x-m*y if k+1==len(mat[j]) else (x-m*y)%p for k,(x,y) in enumerate(zip(mat[j],mat[i]))]
    assert all(row[:-1]==[int(i==j) for j in range(len(ts))] for i,row in enumerate(mat))
    return tuple(row[-1] for row in mat)

def independent(b,c):
    U,V,z,x=C.gens()
    ts=(1,b,c); D=(inv(6),U,V)
    def fit(ys,vs,t):
        return sum(v*prod((t-s)*inv(q-s) for s in ys if s!=q) for q,v in zip(ys,vs))
    T0=(c*0+b**3*inv(6)-U)*inv(b-1)
    dl=b*inv(2)-T0*inv(b)
    H=lambda s:fit(ts[:2],(U*inv(2),U*dl+T0*inv(6)),s)
    L=lambda s:fit(ts[:2],(3*U*inv(2),(1+b)*U+b**3*(b-2)*inv(12)),s)
    Y=gaussian(ts,(U*c*c*inv(2),U*(c**3*inv(3)+V),U*c**4*inv(4)+V*L(c)))
    L5=lambda x:fit(ts,(9*U*V*inv(5),V*(T0+dl*b**4-b**5*inv(5)),sum(q**4*w for q,w in zip(ts,Y))-U*c**5*inv(5)),x)
    def K(k,x):
        sam=(U*V*inv(2),V*(U*dl*b**k+T0*inv(6)),
             sum(q**k*d*w for q,d,w in zip(ts,D,Y)))
        return fit(ts,sam,x)
    sig2=b+c+b*c; sig1=1+b+c
    GN=lambda r: L5(r)-sig1*V*L(r)+U*V*sig2
    NX=lambda t,u,v: L5(t)-(z+u+v)*V*L(t)+U*V*(z*(u+v)+u*v)
    others=tuple(tuple(s for j,s in enumerate(ts) if i!=j) for i in range(3))
    de=prod(z-s for s in ts);dx=prod(x-s for s in ts)
    M0=sum(d*(-3*z*z+5*(s+t)*z-10*s*t)*inv(60*r*(r-s)*(r-t))
           for d,r,(s,t) in zip(D,ts,others))
    Dp=sum(d*NX(z,s,t)*inv(r*(r-s)*(r-t)) for d,r,(s,t) in zip(D,ts,others))-(K(1,z)-z*V*H(z))
    U0=Dp*de*(K(1,x)-x*V*H(x))
    V0=Dp*de*(K(2,x)-x*K(1,x))
    for d,r,(s,t) in zip(D,ts,others):
        k=Dp*d*(r-x)*(z-s)*(z-t)*NX(x,s,t)*inv(r*(r-s)*(r-t))
        U0+=k;V0+=r*k
    U0+=U*V*z*z*M0*(z-x)*GN(x)
    V0+=U*V*z*z*z*M0*(z-x)*GN(x)
    V0+=Dp*dx*((z+x)*K(1,z)-z*x*V*H(z)-K(2,z)+
                sum(d*(r-x)*NX(z,s,t)*inv(r*(r-s)*(r-t)) for d,r,(s,t) in zip(D,ts,others)))
    q=x*dx*(x-z)
    def integ(r):
        return sum(C.from_dict({(i,j,k,0):co*pow(r,l+1,p)*inv(l+1)})
                   for (i,j,k,l),co in q.to_dict().items())
    Q=fit(ts,[d*(z-s)*(z-t)*integ(r) for d,r,(s,t) in zip((6*U*V,V,U),ts,others)],x)
    return Q,U0,V0

def co(f,j,k):
    return C.from_dict({tuple(t if i!=j else 0 for i,t in enumerate(ix)):v
                        for ix,v in f.to_dict().items() if ix[j]==k})
def quad(f,g,j,n):
    assert f.degrees()[j]==2 and g.degrees()[j]<=n
    f0,f1,f2=(co(f,j,i) for i in range(3))
    pow2=[C.constant(1)]
    for k in range(n-1):pow2.append(pow2[-1]*f2)
    a,b=C.constant(0),C.constant(1)
    A=pow2[-1]*co(g,j,0); B=C.constant(0)
    for k in range(1,n+1):
        t=pow2[n-k]*co(g,j,k)
        A+=a*t; B+=b*t
        a,b=-b*f0,a*f2-b*f1
    q,r=divmod(f2*A*A-f1*A*B+f0*B*B,pow2[-1])
    assert r.is_zero()
    return q
def padded(f,g,i,n):
    assert f.degrees()[i]==2 and g.degrees()[i]<=n
    return quad(f,g,i,n) if direct else f.resultant(g,i)*co(f,i,2)**(n-g.degrees()[i])
def emit(f):
    d=f.degrees()
    assert d[1:]==(0,0,0)
    fs=f.to_dict()
    return tuple(int(fs.get((i,0,0,0),0))%p for i in range(d[0]+1))
def gcd_degree(a,b):
    while b:
        a=list(a); u=inv(b[-1])
        while a and len(a)>=len(b):
            j=len(a)-len(b); x=a[-1]*u%p
            for k,e in enumerate(b):a[j+k]=(a[j+k]-x*e)%p
            while a and not a[-1]:a.pop()
        a,b=b,tuple(a)
    return len(a)-1

def compute(a,b,c):
    Ctx=C
    U,V,z,x=Ctx.gens()
    b,c=b*inv(a)%p,c*inv(a)%p
    assert b and c and b!=1 and c!=1 and b!=c
    def read(table):
        return Ctx.from_dict({(k,l,m,0):n*inv(d)*pow(b,i,p)*pow(c,j,p)
                              for (i,j,k,l,m),n,d in table})
    # Polynomial table may have several fixed-clock monomials per U,V,z entry.
    def readd(table):
        dic={}
        for (i,j,k,l,m),n,d in table:
            ii=(k,l,m,0)
            dic[ii]=(dic.get(ii,0)+n*inv(d)*pow(b,i,p)*pow(c,j,p))%p
        return Ctx.from_dict(dic)
    F,R,S0=map(readd,(tab['F'],tab['R'],SB))
    Q,B,Cc=(independent if direct else standard)(b,c)
    Tb=padded(Q,B,3,3); Tc=padded(Q,Cc,3,4)
    Hb=padded(F,Tb,1,11); Hc=padded(F,Tc,1,12)
    Ab=padded(R,Hb,2,38); Ac=padded(R,Hc,2,48)
    assert Ab.degrees()==(182,0,0,0) and Ac.degrees()==(220,0,0,0)
    L=b**3*(b-2)*(c-1)-6*(2*b-1)*(b-c)*U
    L0=b*(2*b-c)*(b-c)-6*(c-1)*(c-2)*U
    def Rz(t):return sum(t**i*co(R,2,i) for i in range(3))
    G=U**22*L**4*L0**4*(Rz(1)*Rz(b)*Rz(c))**4*(6*U-b*b)**4*(6*U-b**3)**6*(6*(c+1)*U-b*b*(b+c))**2*S0**2
    assert G.degrees()==(80,0,0,0)
    A,rem=divmod(Ab,G)
    assert rem.is_zero() and A.degrees()==(102,0,0,0)
    g=(gcd_degree(emit(A),emit(Ac)) if direct else A.gcd(Ac).degrees()[0])
    assert g==0,(p,a,b,c)
    return emit(Ab),emit(Ac),emit(G),emit(A)

Hull=(1,-27,225,-825,1485,-1287,429)
for p in (202751,202987):
    assert p>13 and all(p%i for i in range(2,isqrt(p)+1))
    C=fmpz_mod_mpoly_ctx.get(('U','V','z','x'),p)
    if direct:
        def val(v):
            x=0
            for k in reversed(Hull):x=(x*v+k)%p
            return x
        ns=tuple(i for i in range(p) if val(i)==0)
    else:
        P0=fmpz_mod_poly_ctx(p); a,fs=P0(list(Hull)).factor()
        assert int(a)==429 and all(f.degree()==k==1 for f,k in fs)
        ns=tuple(sorted(int(-x[0]/x[1]) for x,k in fs))
    assert len(ns)==6 and not(set(ns)&{0,1}) and len(set(ns))==6
    h=sha256(); r=[1]*4;count=0
    for a,b,c in permutations(ns,3):
        coeffs=compute(a,b,c)
        h.update((dumps((a,b,c,coeffs),separators=(',',':'))+'\n').encode())
        r=[v*f[-1]%p for v,f in zip(r,coeffs)]
        count+=1
    assert count==120 and all(r)
    print(p,count,'raw degrees 182/220; exact guarded residue quotient degree 102, gcd degree zero;',
          'leader products:',*r,'complete coefficient digest:',h.hexdigest(),flush=True)

