"""Exact original forward trees, reverse words, and signed square/mixed algebra."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import prod
import sympy as S

def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),Q(0))
def mat(A,x):
    return [dot(a,x)for a in A]
def solve(M,B):
    n=len(M)
    A=[list(map(Q,a))+list(map(Q,b))for a,b in zip(M,B,strict=True)]
    for k in range(n):
        j=next(i for i in range(k,n)if A[i][k])
        A[k],A[j]=A[j],A[k]
        z=A[k][k]
        A[k]=[v/z for v in A[k]]
        for i in range(n):
            if i!=k:
                z=A[i][k]
                A[i]=[x-z*y for x,y in zip(A[i],A[k],strict=True)]
    return [row[n:]for row in A]

def ek(i,n):
    return [Q(i==j)for j in range(n)]

def prim(f):
    return [Q(0)]+[a/(k+1)for k,a in enumerate(f)]
def at(f,x):
    z=Q(0)
    for a in reversed(f):z=a+x*z
    return z
def integral(f):
    return sum((v/(j+1) for j,v in enumerate(f)),Q(0))
def nd(nodes):
    f=[Q(1)]
    for x in nodes:
        f=[a-x*b for a,b in zip([Q(0)]+f,f+[Q(0)],strict=True)]
    return f

def graft(t):
    yield tuple(sorted(t+((),)))
    for i,c in enumerate(t):
        for r in graft(c):
            yield tuple(sorted(t[:i]+(r,)+t[i+1:]))
@lru_cache(None)
def size(t):
    return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):
    return size(t)*prod(map(fac,t))
levels=[[()]]
for _ in range(5):
    levels.append(sorted({t for x in levels[-1]for t in graft(x)}))
assert list(map(len,levels))==[1,1,2,4,9,20]
def rkrows(A):
    tt=[]
    for row in A:
        r=list(row)
        for p,v in tt:
            k=r[p]
            if k:r=[a-k*b for a,b in zip(r,v,strict=True)]
        c=next((i for i,x in enumerate(r)if x),None)
        if c is not None:
            k=r[c]
            tt.append((c,[v/k for v in r]))
    return len(tt)
def phi(A):
    @lru_cache(None)
    def f(t):
        if not t:return [Q(1)]*len(A)
        return [prod(z)for z in zip(*(mat(A,f(x))for x in t))]
    return f

def forward():
    F=[list(map(Q,b.split())) for b in ('','1/4','1/8 1/8','0 -1/2 1',
                                       '3/16 0 0 9/16','-3/7 2/7 12/7 -12/7 8/7')]
    w=[Q(a,90)for a in (7,0,32,12,32,7)]
    ff=phi(F)
    assert all(dot(w,ff(t))==Q(1,fac(t)) for ts in levels[:5]for t in ts)
    c=mat(F,[Q(1)]*6)
    F.append(w)
    reads=[ek(0,7),ek(6,7),w+[Q(0)],[a*b for a,b in zip(w,c)]+[Q(0)]]
    moments=lambda n:[[Q(j==0),Q(1),Q(1,j+1),Q(1,j+2)]for j in range(n)]
    D3=solve(list(map(list,zip(*moments(4)))),reads)
    F.append([at(prim(u),Q(1,2))for u in zip(*D3)])
    assert mat(F,[Q(1)]*8)[-2:]==[1,Q(1,2)]
    D4=solve(list(map(list,zip(*[r+[Q(1,2)**j]for j,r in enumerate(moments(5))]))),
             [r+[Q(0)]for r in reads]+[ek(7,8)])
    ff=phi(F)
    def rho(t):
        m=size(t)
        nom=[Q(j==m-1)*Q(m,fac(t))for j in range(max(m,5))]
        dec=mat(D4,ff(t))+[Q(0)]*max(0,m-5)
        return [a-b for a,b in zip(nom,dec,strict=True)]
    def sf(x):
        return '['+''.join(map(sf,x))+']'
    assert all(not any(rho(t))for ts in levels[:4]for t in ts)
    h=[Q(i)for i in (0,1,-3,2,0)]
    assert all(rho(t)==[rho(t)[1]*z for z in h]for t in levels[4])
    tx=next(t for t in levels[4]if any(rho(t)))
    ux=next(t for t in levels[5]if len(t)>1 and () in t and integral(rho(t)))
    assert max(map(size,ux))<=4 and at(rho(ux),0)==at(rho(ux),1)==0
    print('Actual rational F8 source example:',sf(tx),'h scale',rho(tx)[1],
          '; nonunary',sf(ux),'mean defect',integral(rho(ux)))

def reverse():
    R=[list(map(Q,b.split())) for b in ('','3/10','-3/20 3/4','181/216 -245/216 35/27',
       '7/54 50/189 25/54 1/7','-2032/675 3868/945 -86/135 -92/175 12/25')]
    c=mat(R,[Q(1)]*6)
    assert c==[0,Q(3,10),Q(3,5),1,1,Q(2,5)]
    d=[a-u*u/2 for a,u in zip(mat(R,c),c,strict=True)]
    D=solve([[u**k for k in range(4)]+[a,u*a]for u,a in zip(c,d)],
            [ek(i,6)for i in range(6)])[:4]
    assert D[0]==ek(0,6) and [sum(x) for x in zip(*D)]==ek(4,6)
    words={():([Q(1)]*6,[Q(1)])}
    for j in range(1,6):
        for w in product((0,1),repeat=j):
            u,f=words[w[1:]]
            words[w]=([a*b for a,b in zip(c,u)],[Q(0)]+f) if w[0] else (mat(R,u),prim(f))
    def delta(w):
        u,f=words[w]
        r=mat(D,u)
        L=max(len(r),len(f))
        return [a-b for a,b in zip(f+[Q(0)]*(L-len(f)),r+[Q(0)]*(L-len(r)),strict=True)]
    assert all(not any(delta(w))for w in words if len(w)<=3)
    V=[delta(w)for w in words if len(w)==4]
    B=[delta(w)for w in words if len(w)==5 and w[0]]+[z+[Q(0)]for z in V]
    assert all(at(f,0)==at(f,1)==0 for f in B)
    assert rkrows(V)==2 and rkrows(B)==4
    print('Actual rational R6: exact first three reverse words; literal endpoints; old excess ranks 2 and 4.')

X=S.Symbol('X')
def im(p):
    return S.integrate(S.expand(p),(X,0,1))
def jac(j):
    return S.Poly(S.jacobi(j,1,1,2*X-1),X).monic().as_expr()

def algebra():
    G4,G=jac(4),jac(5)
    w=X*(1-X)
    h=X*(X-1)*(2*X-1)
    K=X*(X-1)*(X*X-X+S.Rational(1,5))
    assert [K.subs(X,z)for z in [0,1]]==[0,0] and K.subs(X,S.Rational(1,2))
    assert im(K)==0 and im(X*K)==0 and im(h)==0
    assert S.expand(S.diff(X**2*(X-1)**2/2,X)-h)==0
    gg=[]
    aa=[]
    for j,ell in enumerate([1-X,X]):
        z=G.subs(X,j)
        a=im(ell*G)
        assert z and a/z==S.Rational(1,42) and im(ell*G*G)==a*z
        assert all(im(ell*G*X**k)==a*(j**k) for k in range(6))
        gg.append(z);aa.append(a)
    assert gg[0]<0<gg[1] and gg[0]==-gg[1]
    C,F=S.symbols('C F')
    sg=C*G+F*G4
    assert im(sg*(G-gg[0]*(1-X)-gg[1]*X))==0
    assert all(im(w*G*X**j)==0 for j in range(5))
    assert all(im(w*G4*X**j)==0 for j in range(4))

    a,g,l,m,u,sg0,A,k=S.symbols('a g l m u s A k')
    assert S.cancel((a*g-l*g*g+(a-l*g)**2/m)-(a-l*g)*(g+(a-l*g)/m))==0
    assert S.cancel((-l*sg0*g+g*(m*k-(A-l*sg0+l*k))).subs(m,l-a/g)
                    -(-g*A-a*k))==0

    epsilon=S.Rational(1,10000)
    N=S.expand((X-S.Rational(13,100))*G+epsilon*G4)
    assert N.subs(X,0)>0 and N.subs(X,1)>0 and N.subs(X,S.Rational(1,2))
    assert S.gcd(G,N)==1
    for lo,hi in [(8509,8512),(13009,13012),(26538,26541),
                  (49990,49993),(73436,73441),(91508,91513)]:
        a,b=[S.Rational(k,100000)for k in (lo,hi)]
        assert 0<a<b<1 and N.subs(X,a)*N.subs(X,b)<0
    assert all(im(w*N*X**j)==0 for j in range(4))
    r=im(w*(G*G-N*G4))
    assert r==-epsilon*im(w*G4*G4) and r<0
    assert r/(gg[0]*N.subs(X,0))>0 and -r/(gg[1]*N.subs(X,1))>0
    print('G endpoint constants:',gg,'moments',aa,
          '; six signed-square mesh roots and exact positive endpoint donor magnitudes.')
    print('Both diagonal square eliminations and the mixed surviving endpoint term checked.')

if __name__=='__main__':
    forward()
    reverse()
    algebra()
