#!/usr/bin/env python3
"""Complete pair-of-quadratics sentinel proof for two genuine exterior projections."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import permutations
from json import loads
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(t.split('\t') for t in (here/'PINNED.tsv').read_text().splitlines()[1:])
def loc(s):
    n,d=next((n,d) for n,d in pins.items() if n.endswith(s))
    return next(r/n for r in roots if (r/n/'SHA256SUMS').is_file() and
                sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==d)
src=loc('-fourth-copy-no-prior-clock-locus')/'gate.py'
tree=parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(t,For) for t in tree.body[:-1])
L=ModuleType('actual_vandermonde')
L.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),L.__dict__)
C=loads((loc('-fourth-local-norm-with-debit')/'coeffs.json').read_text())
if not direct:
    from flint import fmpz_mod_ctx,fmpz_mod_mat,fmpz_mod_mpoly_ctx

class Singular(Exception): pass
def degree2(k,b,c,u,which):
    j=(3 if which=='F' else 4)
    co=[0]*3
    for powers,n,d in C[which]:
        z=powers[j]
        co[z]=(co[z]+n*pow(d,-1,k)*pow(b,powers[0],k)*pow(c,powers[1],k)*pow(u,powers[2],k))%k
    if not co[-1]:raise Singular
    inv=pow(co[-1],-1,k)
    return tuple(n*inv%k for n in co),co[-1]

def tensor(p,ff,rr):
    if not direct:
        Cq=fmpz_mod_mpoly_ctx.get(('v','z'),p)
        v,z=Cq.gens()
        vf=v*v+ff[1]*v+ff[0]; zf=z*z+rr[1]*z+rr[0]
        M=fmpz_mod_ctx(p)
    else:
        fv=((1,0),(0,1),(-ff[0],-ff[1]))
        rz=((1,0),(0,1),(-rr[0],-rr[1]))
    class K:
        def __init__(self,v=0):
            if isinstance(v,K):self.a=v.a
            elif isinstance(v,int):self.a=(v%p,0,0,0)
            else:
                assert len(v)==4
                self.a=tuple(int(r)%p for r in v)
        def __eq__(a,b):
            if isinstance(b,Poly):return NotImplemented
            return a.a==K(b).a
        def __bool__(a):return any(a.a)
        def __neg__(a):return K(tuple(-r for r in a.a))
        def __add__(a,b):
            if isinstance(b,Poly):return NotImplemented
            return K(tuple(x+y for x,y in zip(a.a,K(b).a)))
        __radd__=__add__
        def __sub__(a,b):
            if isinstance(b,Poly):return NotImplemented
            return a+-K(b)
        def __rsub__(a,b):return K(b)+-a
        def __mul__(a,b):
            if isinstance(b,Poly):return NotImplemented
            b=K(b)
            if not a or not b:return K(0)
            if not any(a.a[1:]):return K(tuple(a.a[0]*s for s in b.a))
            if not any(b.a[1:]):return K(tuple(b.a[0]*s for s in a.a))
            if not direct:
                A=Cq.from_dict({(i%2,i//2):x for i,x in enumerate(a.a) if x})
                B=Cq.from_dict({(i%2,i//2):x for i,x in enumerate(b.a) if x})
                vals=((A*B)%vf%zf).to_dict()
                return K(tuple(vals.get((i%2,i//2),0) for i in range(4)))
            out=[0]*4
            for i,h in enumerate(a.a):
                for j,k in enumerate(b.a):
                    if not h or not k:continue
                    for v,vc in enumerate(fv[i%2+j%2]):
                        for z,zc in enumerate(rz[i//2+j//2]):
                            out[v+2*z]+=h*k*vc*zc
            return K(tuple(out))
        __rmul__=__mul__
        def __pow__(a,k):
            assert k>=0
            r=K(1)
            while k:
                if k&1:r=r*a
                k//=2
                if k:a=a*a
            return r
        def matrix(a):
            return list(map(list,zip(*[(a*K(tuple(int(i==j) for i in range(4)))).a for j in range(4)])))
        def inverse(a):
            if not a:raise Singular
            if not any(a.a[1:]):return K(pow(a.a[0],-1,p))
            A=a.matrix()
            if not direct:
                X=fmpz_mod_mat(A,M)
                if not X.det():raise Singular
                return K(tuple(X.inv()[i,0] for i in range(4)))
            A=[r+[int(i==0)] for i,r in enumerate(A)]
            for i in range(4):
                j=next((k for k in range(i,4) if A[k][i]%p),None)
                if j is None:raise Singular
                A[j],A[i]=A[i],A[j]
                v=pow(A[i][i],-1,p); A[i]=[v*x%p for x in A[i]]
                for k in range(4):
                    if k!=i:
                        u=A[k][i]; A[k]=[(x-u*y)%p for x,y in zip(A[k],A[i])]
            return K(tuple(r[-1] for r in A))
        def __truediv__(a,b):return a*K(b).inverse()
        def __rtruediv__(a,b):return K(b)*a.inverse()
        def norm(a):
            M0=a.matrix()
            if not direct:return int(fmpz_mod_mat(M0,M).det())%p
            return sum(sg*prod(M0[i][j] for i,j in enumerate(xx)) for xx,sg in perms[4])%p
    class Poly:
        def __init__(self,t=0):
            if isinstance(t,Poly):self.a=t.a;return
            if isinstance(t,(int,K)):t=(t,)
            arr=[K(z) for z in t]
            while arr and not arr[-1]:arr.pop()
            self.a=tuple(arr)
        def degree(a):return len(a.a)-1
        def __getitem__(a,i):return a.a[i] if i<len(a.a) else K(0)
        def __neg__(a):return Poly(-t for t in a.a)
        def __add__(a,b):
            b=Poly(b)
            return Poly(a[i]+b[i] for i in range(max(len(a.a),len(b.a))))
        __radd__=__add__
        def __sub__(a,b):return a+-Poly(b)
        def __rsub__(a,b):return Poly(b)+-a
        def __mul__(a,b):
            b=Poly(b)
            if not a.a or not b.a:return Poly()
            s=[K(0)]*(len(a.a)+len(b.a)-1)
            for i,x in enumerate(a.a):
                for j,y in enumerate(b.a):s[i+j]+=x*y
            return Poly(s)
        __rmul__=__mul__
        def __call__(a,x):return L.at(a.a,x)
    return K,Poly,K((0,1,0,0)),K((0,0,1,0))

perms={}
def pp(K,R,b,c,U,V,z):
    one,zero=K(1),K(0); x=R((zero,one)); t=(one,b,c); T=t+(z,); e=one/6
    ip,at,taps,card=L.interp,L.at,L.taps,L.basis
    M3,M4=card(K,t,True),card(K,T,True)
    S2,S3=card(K,t[:2],False),card(K,t,False)
    T0=(b**3/6-U)/(b-one); delta=b/2-T0/b
    H=ip(S2,(one/2,delta+e*T0/U))
    L4=ip(S2,(3*one/2,one+b+b**3*(b-2)/(12*U)))
    Y=taps(M3,(c*c/2,c**3/3+V,c**4/4+V*at(L4,c)))
    D=(e,U,V); rows=((one/2,zero,zero),(T0,delta,zero),Y)
    assert sum(d*w for d,w in zip(D,Y))==V*at(H,c)
    K1=ip(S3,tuple(sum(t0*d*w for t0,d,w in zip(t,D,r))/rr for rr,r in zip(D,rows)))
    L5=ip(S3,tuple((sum(t0**4*w for t0,w in zip(t,r))-s**5/5)/rr for rr,s,r in zip(D,t,rows)))
    K2=R(ip(S3,tuple(sum(t0*t0*d*w for t0,d,w in zip(t,D,r))/rr for rr,r in zip(D,rows))))
    def g(y):return taps(M4,(zero,one,at(L4,y),at(L5,y)))
    m=taps(M4,(z*z/2,z**3/3,z**4/4,z**5/5)); gz=g(z)
    M0=sum(d*(t0-z)*w for d,t0,w in zip(D,t,m))
    B1=sum(d*(t0-z)*w for d,t0,w in zip(D,t,gz))-(at(K1,z)-z*at(H,z))
    W=-M0/B1; D4=D+(W,); gx=g(x)
    q=x*prod(x-h for h in T)
    Iq=R([zero]+[q[i]/(i+1) for i in range(6)])
    Q=R(ip(S3,tuple(-Iq(s)/(d*(s-z)) for d,s in zip(D,t))))
    B=R(K1)-x*R(H)-sum(d*(R(s)-x)*w for d,s,w in zip(D4,T,gx))
    kz=(z+x)*at(K1,z)-z*x*at(H,z)+sum(d*(s-z)*(R(s)-x)*w for d,s,w in zip(D,t,gz))
    kx=x*R(K1)+sum(s*(R(s)-x)*d*w for d,s,w in zip(D4,T,gx))
    Hh=(K2-kx)*prod(z-s for s in t)+(kz-K2(z))*prod(x-s for s in t)
    assert Q.degree()<=2 and B.degree()<=3 and Hh.degree()<=4
    if not direct:
        dB=L.detring(K,L.syl(Q,B,2,3,zero))
        dH=L.detring(K,L.syl(Q,Hh,2,4,zero))
    else:
        def calc(G,n):
            A=L.syl(Q,G,2,n,zero); size=2+n
            # Expansion only through nonzero coordinate factors.
            def expand(M,rows):
                if not rows[1]:return one
                row=M[rows[0]]
                idx=[j for j in range(size) if rows[1]>>j&1]
                return sum((-1)**i*row[j]*expand(M,(rows[0]+1,rows[1]^(1<<j)))
                           for i,j in enumerate(idx) if row[j])
            return expand(A,(0,(1<<size)-1))
        dB,dH=calc(B,3),calc(Hh,4)
    gg=(U,V,z,prod(z-s for s in t),M0,B1,dB,dH)
    out=tuple(g.norm() for g in gg)
    if not all(out):raise Singular
    return out

for p in (202751,202987):
    ns=L.prime_nodes(p); products=[1]*10; slot={}; count=0
    perms[4]=tuple((per,(-1)**sum(per[i]>per[j] for i in range(4) for j in range(i+1,4)))
                   for per in permutations(range(4)))
    for a,b,c in permutations(ns,3):
        b,c=b*pow(a,-1,p)%p,c*pow(a,-1,p)%p
        for uu in (1,):
            try:
                ff,f2=degree2(p,b,c,uu,'F');rr,r2=degree2(p,b,c,uu,'R')
                K,R,V,z=tensor(p,ff,rr)
                ns0=pp(K,R,K(b),K(c),K(uu),V,z)+(f2,r2)
            except Singular:
                continue
            products=[g*h%p for g,h in zip(products,ns0)]
            slot[uu]=slot.get(uu,0)+1;count+=1
            break
        else:
            raise ValueError('no complete sentinel',p,a,b,c)
    assert count==120 and all(products)
    print(p,count,'nonidentity slices on four-degree full tensor; sentinel counts and guard norms:', sorted(slot.items()),*products,flush=True)

