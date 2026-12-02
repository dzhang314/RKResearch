#!/usr/bin/env python3
"""Complete exact fixed-clock checks for the paid three-proper/two-exterior ingress."""
from itertools import permutations, combinations
from math import prod
from sys import argv

assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
D=(1,-27,225,-825,1485,-1287,429)

def mod_at(f,u,p):
    a=0
    for k in reversed(f):a=(a*u+k)%p
    return a

def mul(f,g,p):
    out=[0]*(len(f)+len(g)-1)
    for i,v in enumerate(f):
        for j,w in enumerate(g):out[i+j]=(out[i+j]+v*w)%p
    return tuple(out)

def cube_at(a,b,c,z,p):
    q=(0,1)
    for v in (a,b,c,z):q=mul(q,(-v,1),p)
    def I(t,k):
        return mod_at((0,)*(k+1)+tuple(v*pow(i+k+1,-1,p)%p for i,v in enumerate(q)),t,p)
    row=tuple((I(t,0),t*I(t,0),I(t,1)) for t in (a,b,c))
    return sum((-1)**sum(s[i]>s[j] for i,j in combinations(range(3),2))*prod(row[i][s[i]] for i in range(3))
               for s in permutations(range(3)))%p

def stdlib_cubic(a,b,c,p):
    vals=[cube_at(a,b,c,i,p) for i in range(4)]
    # This uniquely recovers every coefficient: determinant degree <= 3.
    out=[0]*4
    base=(1,)
    for i in range(4):
        dd=vals[0]*pow(prod(range(1,i+1)),-1,p)%p
        for j,v in enumerate(base):out[j]=(out[j]+dd*v)%p
        vals=[(y-x)%p for x,y in zip(vals,vals[1:])]
        base=mul(base,(-i,1),p)
    assert out[-1]
    return tuple(out)

def stdlib_res(f,g,p):
    m,n=len(f)-1,len(g)-1
    assert f[-1]%p and g[-1]%p
    rows=[(0,)*i+tuple(reversed(f))+(0,)*(n-1-i) for i in range(n)]
    rows += [(0,)*i+tuple(reversed(g))+(0,)*(m-1-i) for i in range(m)]
    N=m+n
    V=[1]+[0]*((1<<N)-1)
    for mask in range(1<<N):
        if not mask:continue
        inds=[i for i in range(N) if mask>>i&1]
        r=len(inds)-1
        V[mask]=sum((-1)**(r-j)*rows[r][i]*V[mask^(1<<i)] for j,i in enumerate(inds))%p
    return V[-1]

for p in (202751,202987):
    if direct:
        nodes=tuple(x for x in range(p) if mod_at(D,x,p)==0)
        def ct(a,b,c): return stdlib_cubic(a,b,c,p)
        def ar(C,i): return C[i]
        def ev(C,i): return mod_at(C,i,p)
        def res(C,F):return stdlib_res(C,F,p)
        def df(C):return tuple(i*v%p for i,v in enumerate(C) if i)
    else:
        from flint import fmpz_mod_poly_ctx
        R=fmpz_mod_poly_ctx(p); X=R.gen()
        unit,fac=R(list(D)).factor()
        assert int(unit)==429 and len(fac)==6 and all(g.degree()==n==1 for g,n in fac)
        nodes=tuple(sorted(int(-g[0]/g[1]) for g,_ in fac))
        def ct(a,b,c):
            s=a+b+c; t=a*b+a*c+b*c; u=a*b*c
            def I(v,k):
                return sum(v**(j+k+1)*w*pow(j+k+1,-1,p) for j,w in enumerate((0,-u,t,-s,1)))%p
            AA=[I(v,1)-X*I(v,0) for v in (a,b,c)]
            BB=[I(v,2)-X*I(v,1) for v in (a,b,c)]
            return ((b-a)*AA[0]*AA[1]*BB[2]+(a-c)*AA[0]*AA[2]*BB[1]+(c-b)*AA[1]*AA[2]*BB[0])
        def ar(C,i): return int(C[i])
        def ev(C,i): return int(C(i))
        def res(C,F):
            G=R(list(F))
            assert G.degree()==len(F)-1 and C.degree()==3
            return int(C.resultant(G))
        def df(C):return tuple(i*int(C[i])%p for i in range(1,4))
    assert len(nodes)==len(set(nodes))==6 and all(t not in (0,1) for t in nodes)
    norm=[1]*11
    count=0
    for a,b,c in permutations(nodes,3):
        C=ct(a,b,c)
        h=(a*a*b,a*a-4*a*b,a+b)
        k=(a*b*(a+b),a*a+b*b-4*a*b)
        u=(a+b)*(a*b+c*(a+b))-6*a*b*c
        mg=[ar(C,3),h[-1],k[-1],u,res(C,h),res(C,k),res(C,df(C)),
            ev(C,0),ev(C,1),prod(ev(C,t) for t in nodes)]
        J=[]
        for t in (a,b,c):
            fs=(0,1)
            for s in (a,b,c):fs=mul(fs,(-s,1),p)
            def I(deg):return sum(v*t**(i+deg+1)*pow(i+deg+1,-1,p)
                                     for i,v in enumerate(fs))%p
            J.append(res(C,(I(1),-I(0))))
        mg.append(prod(J))
        assert all(v%p for v in mg),(p,a,b,c,mg)
        norm=[x*v%p for x,v in zip(norm,mg)]
        count+=1
    assert count==120 and all(norm)
    print(p,count,'complete ordered triples; leading, W, resultant, simplicity and exclusion guards:',*norm)

