#!/usr/bin/env python3
"""Nine-pool seed origin: exact saturated axis and modular fibre ranks."""
from itertools import combinations
from functools import reduce
from math import gcd,lcm
from flint import fmpq,fmpq_poly,fmpq_mpoly_ctx,fmpz,fmpz_poly,nmod_mpoly_ctx

P=103
X=fmpq_poly([0,1])

def jac(n):
 f=(X*(1-X))**(n+1)
 for _ in range(n):f=f.derivative()
 q,s=divmod(f,X*(1-X));assert not s
 return q/q[n]
A,B=jac(6),jac(7)

def res(x):
 x=fmpq(x);return int(x.numer())*pow(int(x.denom()),-1,P)%P

def forms(C,iv,scalar):
 a,r,x=C.gens(); O=C.constant(0); b=a*r
 def ev(P,x):return sum((scalar(c)*x**k for k,c in enumerate(P)),O)
 def exact(f,g):
  q,s=divmod(f,g);assert not s
  return q
 def det(M):
  if len(M)==1:return M[0][0]
  return sum(((-1)**j*c*det([r[:j]+r[j+1:] for r in M[1:]]) for j,c in enumerate(M[0]) if c),O)
 def cof(M):return [(-1)**j*det([r[:j]+r[j+1:] for r in M]) for j in range(len(M)+1)]
 Aa,Ab,Ba,Bb=ev(A,a),ev(A,b),ev(B,a),ev(B,b)
 mu=exact(a*Ba*Ab-b*Aa*Bb,b-a)
 nu=exact(Aa*Bb-Ab*Ba,b-a)
 W=exact(Ba*Bb*ev(A,x)+(mu+nu*x)*ev(B,x),(x-a)*(x-b))
 M=[[iv(j+2)-a*iv(j+3) for j in range(4)],[iv(j+3)-a*iv(j+4) for j in range(4)],
    [r**j*(-iv(j+2)+(1+a)*r*iv(j+3)-a*r*r*iv(j+4)) for j in range(4)]]
 Q=[a**(3-i)*exact(j,(r-1)**2) for i,j in enumerate(cof(M))]
 q=sum((f*x**k for k,f in enumerate(Q)),O)
 r0=W.resultant(q,'x')
 cards=[]
 for i in range(7):
  f=fmpq_poly([1])
  for j in range(7):
   if i!=j:f=f*(X-j)/(i-j)
  cards.append(scalar(f[1]))
 r1=sum((c*W.resultant(q+i,'x') for i,c in enumerate(cards)),O)
 beta=lambda k:iv((k+2)*(k+3))
 m=[sum((c*(beta(i+k+2)-(a+b)*beta(i+k+1)+a*b*beta(i+k)) for k,c in enumerate(Q)),O) for i in range(9)]
 H=[[m[i+j] for j in range(5)] for i in range(5)];D=det(H)
 h=[]
 for j in range(3):
  h.append(sum((f*((1-x**(k+j+1))*iv(k+j+1)-(1-x**(k+j+2))*iv(k+j+2)) for k,f in enumerate(Q)),O))
 L=exact(h[0]*h[2]-h[1]**2,(x-1)**6); R=W.resultant(L,'x')
 return [r0,r1,D,R]

# The expected sextic is the actual surviving a-axis factor.
A6 = [1050,-4200,6935,-6000,2828,-672,60]
PAIRS = [(0,2),(1,2),(2,3)]
SHAPE = [(72,36,0),(66,33,0),(40,20,0),(144,72,0)]

from flint import fq_default_ctx, fq_default_poly_ctx


def integer_coeff(f):
    vals = f.to_dict()
    den = lcm(*(int(c.denom()) for c in vals.values()))
    vals = {ij:int(c*den) for ij,c in vals.items()}
    content = gcd(*vals.values())
    assert den % P and content % P
    d,n,k = map(int,f.degrees())
    assert k == 0
    return [fmpz_poly([vals.get((i,j,0),0)//content for i in range(d+1)])
            for j in range(n+1)]


def fixed(f,g,m,n):
    i,j = f.degree(),g.degree()
    if i < 0 or j < 0 or (i < m and j < n):
        return fmpz(0)
    z = f.resultant(g)
    if i < m:
        z *= (-1)**(n*(m-i))*g[n]**(m-i)
    if j < n:
        z *= f[m]**(n-j)
    return z


def interpolate(vals):
    fac = fmpz(1)
    coeff = []
    for k in range(len(vals)):
        c, rem = divmod(vals[0],fac)
        assert rem == 0
        coeff.append(c)
        vals = [b-a for a,b in zip(vals,vals[1:])]
        fac *= k+1
    f = fmpz_poly()
    for k,c in reversed(list(enumerate(coeff))):
        f = f*fmpz_poly([-k,1])+c
    return f


def exact_axis(E, C, third):
    F = [integer_coeff(f) for f in E]
    g = fmpz_poly()
    ladder = []
    for i,j in PAIRS[:2]:
        m,n,_ = map(int,E[i].degrees())
        s,t,_ = map(int,E[j].degrees())
        lim = m*t+n*s

        def at(x):
            return fixed(fmpz_poly([f(x) for f in F[i]]),
                         fmpz_poly([f(x) for f in F[j]]),n,t)

        r = interpolate([at(x) for x in range(lim+1)])
        assert r(-1) == at(-1) and r(lim+1) == at(lim+1)
        g = g.gcd(r)
        ladder.append((r.degree(),g.degree()))
        print('exact pair',i,j,'degree',r.degree(),'gcd',g.degree(),flush=True)
    assert ladder == [(2400,2400),(2194,1485)]
    u = fmpz_poly([0,1])
    g //= gcd(*(int(c) for c in g.coeffs()))
    exponents = []
    for d in (u,u-1,fmpz_poly(A6)):
        removed = 0
        while (common := g.gcd(d)).degree() > 0:
            removed += common.degree()
            g //= common
        exponents.append(removed)
    assert exponents == [445,50,150] and g.degree()==840
    a,r,x = C.gens()
    reduced = sum((int(c)%P*a**i for i,c in enumerate(g.coeffs())),C.constant(0))
    assert reduced.degrees() == (840,0,0)
    assert int(g.leading_coefficient()%P)==58 and reduced.gcd(third)==C.constant(1)
    print('exact removed degrees 445/50/150; residual degree 840 and lead 58 mod103; third gcd 1')

def modular_axis(C,E):
    a,r,x = C.gens()
    R = [E[i].resultant(E[j],'r') for i,j in PAIRS]
    g = reduce(lambda f,h:f.gcd(h),R)
    assert [f.degrees() for f in R] == [(2400,0,0),(2194,0,0),(4800,0,0)]
    bare = sum((c*a**i for i,c in enumerate(A6)),C.constant(0))
    assert g == a**445*(a-1)**50*(pow(A6[-1],-1,P)*bare)**25
    print('103 projected degrees 2400/2194/4800; gcd degree 645')
    return R[2]


def kernel(mat):
    zero = 0*mat[0][0]
    mat = [row[:] for row in mat]
    pivots, n = [],len(mat[0])
    for k in range(n):
        found = next((j for j in range(len(pivots),len(mat)) if mat[j][k] != 0),None)
        if found is None:
            continue
        i = len(pivots)
        mat[i],mat[found] = mat[found],mat[i]
        p = mat[i][k]
        mat[i] = [a/p for a in mat[i]]
        for j in range(len(mat)):
            if j != i:
                c = mat[j][k]
                mat[j] = [a-c*b for a,b in zip(mat[j],mat[i])]
        pivots.append(k)
        if len(pivots) == len(mat):
            break
    out = []
    for k in range(n):
        if k not in pivots:
            a = [zero]*n
            a[k] = zero+1
            for j,i in enumerate(pivots):
                a[i] = -mat[j][k]
            out.append(a)
    return out


def local(F,a,r):
    iv = lambda n:F(pow(n,-1,F.characteristic()))
    return [
        [iv(j+2)-a*iv(j+3) for j in range(4)],
        [iv(j+3)-a*iv(j+4) for j in range(4)],
        [r**j*(-iv(j+2)+(1+a)*r*iv(j+3)-a*r*r*iv(j+4)) for j in range(4)],
    ]


def grid(A,B,X,a,b):
    Aa,Ab,Ba,Bb = A(a),A(b),B(a),B(b)
    nu = (Aa*Bb-Ab*Ba)/(b-a)
    assert nu != 0
    mu = (a*Ba*Ab-b*Aa*Bb)/(b-a)
    f,r = divmod(Ba*Bb*A+(mu+nu*X)*B,(X-a)*(X-b))
    assert r.is_zero() and f.degree()==6
    return f


def specialize(f,a,K,F):
    out = [F(0)]*(f.degrees()[1]+1)
    powers = [a**k for k in range(f.degrees()[0]+1)]
    for (i,j,k),c in f.to_dict().items():
        assert k==0
        out[j] += int(c)*powers[i]
    return K(out)


def independent_fibres(E):
    F = fq_default_ctx(P,4,'w')
    K = fq_default_poly_ctx(F)
    aa = [u for u,m in K(A6).roots() if m==1]
    assert len(aa)==6
    A0,B0 = K([res(c) for c in A]),K([res(c) for c in B])
    done, degrees = 0,[]
    created = {}
    for a in aa:
        assert a!=0 and a!=1
        rows = [specialize(f,a,K,F) for f in E]
        assert [r.degree() for r in rows] == [36,33,20,72]
        roots = reduce(lambda f,g:f.gcd(g),rows).roots()
        assert len(roots)==1 and roots[0][1]==5
        r = roots[0][0]
        b = a*r
        assert r!=0 and r!=1 and b!=1
        W = grid(A0,B0,K.gen(),a,b)
        assert all(W(t)!=0 for t in (F(0),F(1),a,b))
        fac = W.factor()[1]
        assert all(m==1 for f,m in fac)
        d = 4*lcm(*(f.degree() for f,m in fac))
        degrees.append(d)
        if d not in created:
            G = fq_default_ctx(P,d,'z')
            L = fq_default_poly_ctx(G)
            ms = [t for t,k in L([int(c) for c in F.modulus()]).roots() if k==1]
            assert len(ms)==4
            created[d] = G,L,ms[0],L([res(c) for c in A]),L([res(c) for c in B])
        G,L,t,Ag,Bg = created[d]
        embed = lambda q:sum((int(c)*t**j for j,c in enumerate(q.to_list())),G(0))
        aa0,rr0 = embed(a),embed(r)
        w = grid(Ag,Bg,L.gen(),aa0,aa0*rr0)
        misses = [t for t,m in w.roots() if m==1]
        assert len(misses)==6
        bas = kernel(local(G,aa0,rr0))
        assert len(bas)==2
        q0,q1 = (L([c*aa0**(3-k) for k,c in enumerate(row)]) for row in bas)
        for t,s in combinations(misses,2):
            assert q0(t)*q1(s)-q0(s)*q1(t) != 0
            done += 1
    assert done==90 and sorted(degrees)==[12,12,20,20,20,20]
    print('six independent fibres; split degrees',sorted(degrees),';',done,'root-pair tests')


def dependent_fibres():
    from itertools import permutations
    for p,d in ((103,4),(1033,1)):
        F = fq_default_ctx(p,d,'w')
        K = fq_default_poly_ctx(F)
        cast = lambda c:F(int(c.numer())*pow(int(c.denom()),-1,p))
        roots = [t for t,m in K([cast(c) for c in B]).roots() if m==1]
        assert len(roots)==7
        total = 0
        for a,b,s in permutations(roots,3):
            mat = local(F,a,b/a)
            mat.append([(s/a)**k for k in range(4)])
            assert not kernel(mat)
            total += 1
        assert total==210
        print('both-outer-Jacobi-root checks',p,total)


if __name__=='__main__':
    import sys
    C = nmod_mpoly_ctx.get(('a','r','x'),P)
    modular = forms(C,lambda n:pow(n,-1,P),res)
    assert [f.degrees() for f in modular] == SHAPE
    third = modular_axis(C,modular)
    if sys.argv[1:] != ['--mod-only']:
        assert not sys.argv[1:]
        E = forms(fmpq_mpoly_ctx.get(('a','r','x')),lambda n:fmpq(1,n),fmpq)
        assert [f.degrees() for f in E] == SHAPE
        for f,g in zip(E,modular):
            assert C.from_dict({ij:res(val) for ij,val in f.to_dict().items()}) == g
        exact_axis(E,C,third)
    independent_fibres(modular)
    dependent_fibres()
