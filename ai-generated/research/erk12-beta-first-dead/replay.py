"""Independent literal finite-place and quintic trace check of the first-dead fixture."""
from dead import *
from modular_replay import f,M,polynomial,linear_roots,dist,mom,mp_eval,power,sum_poly
from head13 import basis,solve,ae,catalog
from head13 import tree as field_tree
from math import prod

def scalar(c):
    H=f.Field();z,o=H.zero,H.one
    B=nod(c);n=5
    moments=[mp_eval([0]*i+B)for i in range(2*n)]
    V=solve([[moments[i+j]for j in range(n)]for i in range(n)],[-x for x in moments[n:]],H)+[o]
    N=mul(B,V);Np=derivative(N)
    q=lambda A:rem(A,V)
    mm=lambda A,B:q(mul(A,B))
    for d in [derivative(V),mul(F,mul(P6,mul(B,[-M(DEAD),o]))),Np]:
        assert polynomial(V,f.PR).gcd(polynomial(d,f.PR)).degree()==0
    def inverse(A):
        pol=s.invert(polynomial(A,f.PR),polynomial(V,f.PR))
        return [M(int(x))for x in pol.all_coeffs()[::-1]]
    K=[sum(N[i+j+1]*mom(j)for j in range(len(N)-1-i))for i in range(len(N)-1)]
    W=mm(mm(K,mm(F,F)),inverse(Np));inverse(W)
    pm=[ev(F,x)**2*ev(K,x)/ev(Np,x)for x in c];assert all(pm)
    rev=V[::-1];trace=[M(n)]
    for j in range(1,n):
        trace.append(-sum(rev[i]*trace[j-i]for i in range(1,j))-j*rev[j])
    def tr(A):return sum(u*v for u,v in zip(q(A),trace,strict=True))
    for j in range(15):
        got=sum(p*t**j/ev(F,t)**2 for p,t in zip(pm,c,strict=True))
        got+=tr(mm(mm(W,power([z,o],j,V)),inverse(mm(F,F))))
        assert got==mom(j)
    return pm,V,W,mm,tr,inverse

def census():
    for p in s.primerange(43,1100):
        f.PR=p
        try:
            _=[M(v)for v in [DEAD,E,QE,Q0]+LATE+P6+J]
            _=[mom(i)for i in range(16)]
        except (ZeroDivisionError,ValueError):continue
        guard=list(map(M,[0,E,DEAD]+LATE))
        if not dist(guard):continue
        for yi in range(p):
            y=M(yi)
            if y in guard or not ev(P6,y):continue
            try:
                f0=nod([M(0),M(E),y])
                G=[resid(t,y)for t in [f0,[0]+f0]]
                a,b=[polynomial(qmon(L,[-y,M(1)]),p)for L in G]
                for z in linear_roots(a.gcd(b),p):
                    if z in guard+[y]or not ev(P6,z):continue
                    R=fourth_dead(y,z)
                    for w in linear_roots(polynomial(R,p),p):
                        if not dist(guard+[y,z,w])or not all(ev(P6,t)for t in [w]+LATE):continue
                        try:
                            scalar([y,z,w]+list(map(M,LATE)))
                            return p,y.n,z.n,w.n
                        except (ZeroDivisionError,AssertionError,ValueError):pass
            except (ZeroDivisionError,AssertionError,ValueError):continue
    raise RuntimeError('no denominator-safe place')

def literal(pr,y,z,w):
    f.PR=pr;H=f.Field();S0,O=H.zero,H.one
    y,z,w=map(M,[y,z,w])
    assert all(not u for u in system(y,z)) and not ev(fourth_dead(y,z),w)
    ca=[y,z,w]+list(map(M,LATE))
    p,V,W,mm,tr,inverse=scalar(ca)
    e=M(E);x=M(DEAD)
    base=s.Rational(E.numerator,E.denominator)
    A=[[M(a)for a in row]for row in oldhead(base)]
    B=[M(a)for a in head(base)[6][:5]]
    Fc=field_tree(A,TT,H)
    def sol(T,fun):return solve([Fc[t]for t in T],[fun(t)for t in T],H)
    def I0(t,c):return c**size(t)/size(t)
    def h(c):return ev(P6,c)/ev(F,c)
    def J0(c):return ev(J,c)/ev(J,e)
    A.append(sol(T3,lambda t:I0(t,x)));Fc=field_tree(A,TT,H)
    K={t:(ae(A[7],Fc,t,H)-I0(t,e))/ev(P6,e)for t in T4}
    A.append(sol(T4,lambda t:I0(t,y)+h(y)*K[t]))
    Fc=field_tree(A,TT,H)
    a={t:ae(B,Fc,t,H)-I0(t,e)for t in TT}
    L={t:linterp(e,y,(ae(A[7],Fc,t,H)-I0(t,e)-a[t])/ev(P6,e),
                    (ae(A[9],Fc,t,H)-I0(t,y)-a[t]*J0(y))/h(y))for t in TT}
    assert all(L[t]==[K[t],S0]for t in T4)
    for c in ca[1:3]:
        A.append(sol(TT,lambda t:I0(t,c)+a[t]*J0(c)+h(c)*ev(L[t],c)))
        Fc=field_tree(A,TT,H)
    assert len(A)==12 and len(basis(list(Fc.values()),[S0]*len(TT),H))==10
    coeff=[sol(TT,lambda t:O/j if size(t)==j else S0)for j in range(1,6)]
    coeff.append(sol(TT,lambda t:a[t]/ev(J,e)))
    coeff.extend(sol(TT,lambda t:L[t][j])for j in range(2))
    co=list(zip(*coeff,strict=True))
    for c in ca[3:]:
        ww=[c**j for j in range(1,6)]+[ev(J,c),h(c),h(c)*c]
        A.append([sum(u*v for u,v in zip(row,ww,strict=True))for row in co]+[S0]*(len(A)-12))
    assert len(A)==14 and all(len(c)==i for i,c in enumerate(A))
    XXI=[S0,O]
    args=[power(XXI,j,V)for j in range(1,6)]+[rem(J,V)]
    hh=mm(P6,inverse(F));args.extend([hh,mm(hh,XXI)])
    tail=[rem(sum_poly([sc(f,b)for f,b in zip(args,row,strict=True)]),V)for row in co]
    assert sum_poly(tail)==rem(XXI,V)
    assert A[9][8]==y**2*(y-e)**2/(4*x*(x-e)*(x-e/2))!=S0
    gain=A[9][8]/ev(P6,y)
    assert all(b[8]==gain*ev(P6,c)for b,c in zip(A[9:],ca,strict=True))
    assert tail[8]==rem(sc(P6,gain),V)
    pp=[M(Q0),S0,S0,S0]+[M(q)for q in family()]+[S0]+p
    assert len(pp)==14
    cat=catalog(12);F0=field_tree(A,cat,H);prim={}
    for t in cat:
        prim[t]=rem(sum_poly([sc(w,dt*size(t))for w,dt in zip(tail,F0[t][:12],strict=True)]),V)
    n=0;bad=None
    for t in cat:
        k0=size(t)
        if k0>11:continue
        ff=[O]
        for d in t:ff=mm(ff,prim[d])
        err=sum(w*v for w,v in zip(pp,F0[t],strict=True))+tr(mm(W,ff))-O/k0/(k0+1)
        if all(size(v)<=5 for v in t):
            assert not err,(t,err.n)
            n+=1
        if k0==7 and err and bad is None:bad=(t,err.n)
    assert n==572 and bad is not None
    T=[S0]*4+[1/prod(M(t-v)for v in (0,-1,2,3)if t!=v)for t in (0,-1,2,3)]
    assert len(cat)==7813 and all(not sum(a*b for a,b in zip(T,F0[t]))for t in cat)
    print('Exact literal first-dead place:',pr,y.n,z.n,w.n,
          '; all 572 flats and 7813 early nulls; entire physical dead column equals γP₆ on paid ordinaries; nonflat diagnostic',bad)
if __name__=='__main__':
    p=tuple(map(int,sys.argv[1:]))if len(sys.argv)>1 else census()
    print('Denominator-safe prime and low algebraic residues:',p,flush=True)
    literal(*p)
