"""Independent literal split/trace verification of the pole architecture."""
from pole import *
from math import prod
import modular as f
from head13 import head,oldhead,basis,solve,tree,ae,TT,T3,T4,catalog,size
M=f.M
Z0=Q(0)
def polynomial(A,p):
    return s.Poly.from_list([M(a).n for a in A[::-1]],X,modulus=p)
def linear_roots(A,p):
    if A.degree()<1:return []
    d=[]
    for c,n in A.factor_list()[1]:
        if c.degree()==1 and n==1:
            d.append(M(int(-c.TC())*pow(int(c.LC()),-1,p)%p))
    return d
def dist(v):return len({M(w).n for w in v})==len(v)
def mom(j):return M(Lam([0]*j+[Q(1)]))
def mp_eval(A):return sum(M(x)*mom(i)for i,x in enumerate(A))
def power(A,n,V):
    T0=[M(1)]
    for _ in range(n):T0=rem(mul(A,T0),V)
    return T0

def census():
    for p in s.primerange(43,900):
        f.PR=p
        try:
            _=[M(v)for v in [U,E,T,QE,Q0]+P6+J]
            mm=[mom(i)for i in range(17)]
        except (ZeroDivisionError,ValueError):continue
        guard=[M(0),M(E),M(U),M(T)]
        if not dist(guard)or not ev(P6,M(U)):continue
        for yi in range(p):
            y=M(yi)
            if y in guard or not ev(P6,y):continue
            try:
                _,G=gate_basis(y)
                W=nod([M(U),y])
                a,b=(polynomial(qmon(v,W),p)for v in G)
                h=a.gcd(b)
                for z in linear_roots(h,p):
                    if z in guard+[y]or not ev(P6,z):continue
                    g,L=fourth(y,z)
                    for w in linear_roots(polynomial(L,p),p):
                        if not dist(guard+[y,z,w])or not ev(g,w)+ev(P6,w):continue
                        if not ev(P6,w)or not ev(P6,T):continue
                        c=[M(U),y,z,w,M(T)]
                        try:
                            scalar(c)
                            return (p,y.n,z.n,w.n)
                        except (ZeroDivisionError,AssertionError,ValueError):pass
            except (ZeroDivisionError,AssertionError,ValueError):continue
    raise RuntimeError('no exact finite place')
def scalar(c):
    H=f.Field();z,o=H.zero,H.one
    B=nod(c)
    moments=[mp_eval([0]*i+B)for i in range(12)]
    V=solve([[moments[i+j]for j in range(6)]for i in range(6)],[-x for x in moments[6:]],H)+[o]
    N=mul(B,V);Np=derivative(N)
    q=lambda A:rem(A,V)
    mm=lambda A,B:q(mul(A,B))
    for d in [derivative(V),mul(F,mul(P6,B)),Np]:
        assert polynomial(V,f.PR).gcd(polynomial(d,f.PR)).degree()==0
    def inverse(A):
        pol=s.invert(polynomial(A,f.PR),polynomial(V,f.PR))
        return [M(int(x))for x in pol.all_coeffs()[::-1]]
    K=[sum(N[i+j+1]*mom(j)for j in range(len(N)-1-i))for i in range(len(N)-1)]
    W=mm(mm(K,mm(F,F)),inverse(Np));inverse(W)
    pm=[ev(F,x)**2*ev(K,x)/ev(Np,x)for x in c];assert all(pm)
    rev=V[::-1]
    trace=[M(6)]
    for j in range(1,6):
        trace.append(-sum(rev[i]*trace[j-i]for i in range(1,j))-j*rev[j])
    def tr(A):return sum(u*v for u,v in zip(q(A),trace,strict=True))
    for j in range(17):
        got=sum(p*t**j/ev(F,t)**2 for p,t in zip(pm,c,strict=True))
        got+=tr(mm(mm(W,power([z,o],j,V)),inverse(mm(F,F))))
        assert got==mom(j)
    return pm,V,W,mm,tr,inverse

def literal(pr,y,z,w):
    f.PR=pr;H=f.Field();S0,O=H.zero,H.one
    y,z,w=map(M,[y,z,w])
    assert all(not x for x in gate(y,z))
    g,V4=fourth(y,z)
    assert ev(V4,w)==0 and ev(g,w)+ev(P6,w)!=0
    ca=[M(U),y,z,w,M(T)]
    p,V,W,mm,tr,inverse=scalar(ca)
    t0=M(E);x=ca[0]
    Ac=[[M(u)for u in row]for row in oldhead(s.Rational(E.numerator,E.denominator))]
    B=[M(u)for u in head(s.Rational(E.numerator,E.denominator))[6][:5]]
    Fc=tree(Ac,TT,H)
    def sol(S,T,func):return solve([S[t]for t in T],[func(t)for t in T],H)
    def pow0(t,c):return c**size(t)/size(t)
    def h(c):return ev(P6,c)/ev(F,c)
    def J0(c):return ev(J,c)/ev(J,t0)
    Ac.append(sol(Fc,T3,lambda t:pow0(t,x)))
    Fc=tree(Ac,TT,H)
    K={}
    for t in T4:
        K[t]=linterp(t0,x,(ae(Ac[7],Fc,t,H)-pow0(t,t0))/ev(P6,t0),
                     (ae(Ac[8],Fc,t,H)-pow0(t,x))/h(x))
    Ac.append(sol(Fc,T4,lambda t:pow0(t,y)+h(y)*ev(K[t],y)))
    Fc=tree(Ac,TT,H)
    intercept={t:ae(B,Fc,t,H)-pow0(t,t0)for t in TT}
    L={}
    for t in TT:
        v=[(ae(Ac[7],Fc,t,H)-pow0(t,t0)-intercept[t])/ev(P6,t0)]
        v += [(ae(Ac[i],Fc,t,H)-pow0(t,r)-intercept[t]*J0(r))/h(r)for i,r in zip((8,9),(x,y),strict=True)]
        L[t]=solve([[r**j for j in range(3)]for r in (t0,x,y)],v,H)
    assert all(L[t]==K[t]+[S0]for t in T4)
    assert len(basis([L[t]for t in T4],[S0]*len(T4),H))==2
    for c in ca[2:4]:
        Ac.append(sol(Fc,TT,lambda t:pow0(t,c)+intercept[t]*J0(c)+h(c)*ev(L[t],c)))
        Fc=tree(Ac,TT,H)
    assert len(Ac)==12 and len(basis(list(Fc.values()),[S0]*len(TT),H))==10
    coef=[sol(Fc,TT,lambda t:O/j if size(t)==j else S0)for j in range(1,6)]
    coef.append(sol(Fc,TT,lambda t:intercept[t]/ev(J,t0)))
    coef.extend(sol(Fc,TT,lambda t:L[t][j])for j in range(3))
    # Final fixed ordinary receiver (the other six are literal functions
    # of a root of V with the same older twelve donor coefficients).
    a=ca[4]
    w0=[a**j for j in range(1,6)]+[ev(J,a)]+[h(a)*a**j for j in range(3)]
    Ac.append([sum(x*y for x,y in zip(rr,w0,strict=True))for rr in zip(*coef,strict=True)])
    assert all(len(row)==i for i,row in enumerate(Ac))
    r=[S0,O]
    coef=tuple(zip(*coef,strict=True))
    top=[power(r,k,V)for k in range(1,6)]+[rem(J,V)]+[mm(mm(P6,inverse(F)),power(r,k,V))for k in range(3)]
    xrows=[rem(sum_poly([sc(x,c)for x,c in zip(top,a,strict=True)]),V)for a in coef]
    assert sum_poly(xrows)==rem(r,V)
    pp=[M(Q0),S0,S0,S0]+[M(a)for a in family()]+p;assert len(pp)==13
    fixed=[sum(row,S0)for row in Ac]
    assert fixed[8:]==ca
    cat=catalog(12);Fx=tree(Ac,cat,H); prim={}
    for t in cat:
        prim[t]=rem(sum_poly([sc(a,u*size(t))for a,u in zip(xrows,Fx[t][:12],strict=True)]),V)
    flats=0;bad=[]
    for t in cat:
        n=size(t)
        if n>11:continue
        y0=[O]
        for v in t:y0=mm(y0,prim[v])
        r0=sum(p*u for p,u in zip(pp,Fx[t],strict=True))+tr(mm(W,y0))-O/n/(n+1)
        if all(size(v)<=5 for v in t):
            assert not r0,(t,r0.n)
            flats+=1
        if n==7 and r0:bad.append((t,r0.n))
    assert flats==572 and bad
    theta=[M(0)]*4 + [1/prod(M(t-v)for v in (0,-1,2,3)if v!=t) for t in (0,-1,2,3)]
    assert len(cat)==7813 and all(not sum(a*b for a,b in zip(theta,Fx[t]))for t in cat)
    print('Exact raw independent place and sextic trace:',pr,y.n,z.n,w.n,';',flats,'p flats; all 7813 true Θ nulls; size-7 diagnostic',bad[0],flush=True)

def sum_poly(V):
    a=[0]
    for v in V:a=add(a,v)
    return a

if __name__=='__main__':
    v=tuple(map(int,sys.argv[1:]))if len(sys.argv)>1 else census()
    print('Selected denominator-safe place:',v,flush=True)
    literal(*v)
