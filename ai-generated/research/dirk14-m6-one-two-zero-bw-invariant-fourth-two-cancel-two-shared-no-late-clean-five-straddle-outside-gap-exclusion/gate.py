#!/usr/bin/env python3
"""Exact outside-gap eliminants: factor fields vs an independent standard-library quotient ring."""
from itertools import permutations
from math import prod
from pathlib import Path
from os import environ,pathsep
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from sys import argv
import residue_ring as RR
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
paths=tuple(Path(x) for x in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
name,digest=next((n,h) for n,h in pins.items() if n.endswith("-first-gap-clock"))
src=next(r/name for r in paths if (r/name/"SHA256SUMS").is_file() and
         sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
spec=spec_from_file_location("poly_engine",src/"poly_engine.py")
E=module_from_spec(spec)
spec.loader.exec_module(E)

def equations(a,b,c,r,X,Y):
    P,p2,p1,U,V,L1=E.opening(a,b,c,r,X,Y)
    F=p2*X*Y*V**2-p1*V*L1+U*L1**2
    return P,F,V,L1,p2,p1,U
def projector(a,b,c,r):
    x0=E.div(b**3*(b-2*a)*(c-a),12*(b-c)*(b-E.div(a,2)))
    xd=E.div(b**3,6)
    if direct:
        pol=()
        for x,q in enumerate(E.interp_weights(16)):
            P,F,*_=equations(a,b,c,r,E.H((x,)),E.H((0,1)))
            pol=E.add(pol,E.sc(q,E.syl(P.a,F.a,2,5)))
    else:
        P,F,*_=equations(a,b,c,r,E.XX,E.YY)
        assert P.degrees()[1]==2 and F.degrees()[1]==5
        R=P.resultant(F,1).to_dict()
        pol=E.trim(int(R.get((x,0),0)) for x in range(17))
    assert len(pol)==17
    for q in (0,0,0,x0,xd,xd,xd):
        pol,rem=RR.quotrem(pol,(-q,1))
        assert not rem
    assert len(pol)==10
    return E.sc(pol,E.inv(pol[-1]))

def openings(a,b,c,r):
    M=projector(a,b,c,r)
    if direct:
        sf=RR.squarefree(M)
        RR.init(E,p,sf)
        x=RR.B((0,1))
        P,F,V,L1,p2,p1,U=equations(a,b,c,r,x,RR.Poly((0,1)))
        rem=F.rem(P)
        assert rem.degree()==1
        y=-rem[0]/rem[1] # exact unit inversion in the quotient
        assert P(y)==F(y)==0
        z=-x*y*V(y)/L1(y)
        assert p2(y)*z*z+p1(y)*z+x*y*U(y)==0
        assert all(w.inverse()*w==1 for w in (x,y,z))
        yield RR.B,RR.Poly,tuple(map(RR.B,(a,b,c,r))),(RR.B(E.div(a**3,6)),x,y,z),len(sf)-1
    else:
        from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
        RF=fmpz_mod_poly_ctx(p)
        m=RF(list(M))
        k,fac=m.factor()
        assert RF([int(k)])*prod(f**j for f,j in fac)==m
        data=equations(a,b,c,r,E.XX,E.YY)
        for f,mm in fac:
            assert f.is_irreducible()
            K=fq_default_ctx(modulus=f,var="x",check_prime=False,check_modulus=False)
            S=fq_default_poly_ctx(K)
            x=K.gen()
            def ev(poly):
                vals=[K(0)]*(poly.degrees()[1]+1)
                for (m,n),c in poly.to_dict().items():
                    vals[n]+=int(c)*x**m
                return S(vals)
            P,F,V,L1,p2,p1,U=map(ev,data)
            G=P.gcd(F)
            assert G.degree()==1
            y=-G[0]/G[1]
            assert P(y)==F(y)==K(0)
            assert L1(y)!=K(0)
            z=-x*y*V(y)/L1(y)
            assert p2(y)*z*z+p1(y)*z+x*y*U(y)==K(0)
            assert all(w!=K(0) for w in (x,y,z))
            yield K,S,tuple(map(K,(a,b,c,r))),(K(E.div(a**3,6)),x,y,z),f.degree()

def row(K,ts,rhs):
    if not direct:
        out=[]
        for t in ts:
            others=tuple(u for u in ts if u!=t)
            q=[K(1)]
            for u in others:q=[(q[i-1] if i else K(0))-u*(q[i] if i<len(q) else K(0)) for i in range(len(q)+1)]
            den=t*prod(t-u for u in others)
            out.append(sum((u/den)*v for u,v in zip(q,rhs)))
        return tuple(out)
    B=list(rhs)
    n=len(ts)
    A=[[t**k for t in ts] for k in range(1,n+1)]
    for j in range(n):
        i=next(i for i in range(j,n) if A[i][j])
        A[i],A[j],B[i],B[j]=A[j],A[i],B[j],B[i]
        v=A[j][j].inverse()
        A[j]=[v*a for a in A[j]]
        B[j]=v*B[j]
        for i in range(n):
            if i==j:continue
            v=A[i][j]
            A[i]=[a-v*b for a,b in zip(A[i],A[j])]
            B[i]=B[i]-v*B[j]
    assert A==[[int(i==j) for j in range(n)] for i in range(n)]
    return tuple(B)
def interp(ts,vs,x):
    return sum(prod((x-u)/(t-u) if not direct else (x-u)*(t-u).inverse()
                    for u in ts if u!=t)*v for t,v in zip(ts,vs))

def syl(K,f,g,m,n):
    assert f.degree()<=m and g.degree()<=n
    z=K(0)
    F=tuple(f[i] for i in range(m,-1,-1))
    G=tuple(g[i] for i in range(n,-1,-1))
    A=[(z,)*i+F+(z,)*(n-1-i) for i in range(n)]
    A.extend((z,)*i+G+(z,)*(m-1-i) for i in range(m))
    k=m+n
    if not direct:
        A=[list(a) for a in A]
        w=K(1)
        for j in range(k):
            t=next((i for i in range(j,k) if A[i][j]!=z),None)
            if t is None:return z
            if t!=j:A[t],A[j],w=A[j],A[t],-w
            u=A[j][j]
            w*=u
            for i in range(j+1,k):
                v=A[i][j]/u
                A[i]=[x-v*y for x,y in zip(A[i],A[j])]
        return w
    d=[K(1)]+[K(0)]*((1<<k)-1)
    for mask in range(1,1<<k):
        i=mask.bit_count()-1
        inds=[j for j in range(k) if mask>>j&1]
        d[mask]=sum(((-1)**(i-x))*A[i][j]*d[mask^(1<<j)] for x,j in enumerate(inds))
    return d[-1]
def norm(v,degree):
    if direct:
        assert v.inverse()*v==1
        return v.norm()%p
    return int(v**((p**degree-1)//(p-1)))%p

def gap_conditions(K,R,ts,ds,rest,degree):
    x=R([K(0),K(1)])
    taps=[]
    for i,t in enumerate(ts):
        d=ds[i]
        f=[t*t/2]
        if i>=1:f.append(t**3/3+d)
        if i>=2:f.append(t**4/4+d*interp(ts[:2],l4,t))
        if i>=3:f.append(t**5/5+d*interp(ts[:3],l5,t))
        taps.append(row(K,ts[:i+1],tuple(f)))
        if i==1:l4=tuple((sum(t**3*w for t,w in zip(ts,z))-r**4/4)/u for z,r,u in zip(taps,ts,ds))
        if i==2:l5=tuple((sum(t**4*w for t,w in zip(ts,z))-r**5/5)/u for z,r,u in zip(taps,ts,ds))
    l6=tuple((sum(t**5*w for t,w in zip(ts,z))-r**6/6)/u for z,r,u in zip(taps,ts,ds))
    def signed(j,n):return tuple(sum(t**j*d*w for t,d,w in zip(ts,ds,z))/u for z,u in zip(taps[:n],ds))
    H=interp(ts[:2],signed(0,2),x)
    K1=interp(ts[:3],signed(1,3),x)
    K2=interp(ts,signed(2,4),x)
    L4=interp(ts[:2],l4,x)
    L5=interp(ts[:3],l5,x)
    L6=interp(ts,l6,x)
    g=row(K,ts,(K(0),K(1),L4,L5))
    G=K1-x*H-sum(D*g0*(t-x) for t,D,g0 in zip(ts,ds,g))
    Q5=x*prod(x-t for t in ts)
    IQ=R([K(0)]+[Q5[k]/K(k+1) for k in range(Q5.degree()+1)])
    if direct:
        J=interp(ts,tuple(-IQ(u)/d for u,d in zip(ts,ds)),x)
    else:
        from itertools import combinations
        sigma=[sum(prod(z) for z in combinations(ts,k)) for k in (1,2,3)]
        J=L6-sigma[0]*L5+sigma[1]*L4-sigma[2]
    v1=syl(K,G,J,3,3)
    assert v1!=K(0)
    o1=norm(v1,degree)
    assert o1
    o2=[]
    for s in rest:
        assert J(s)!=K(0)
        D=-IQ(s)/J(s)
        assert D!=K(0)
        T=row(K,ts+(s,),(s*s/2,s**3/3+D,s**4/4+L4(s)*D,s**5/5+L5(s)*D,s**6/6+L6(s)*D))
        assert T[-1]==K(0)
        W=tuple(sum(t**j*d*w for t,d,w in zip(ts,ds,T))+s**j*D*T[-1]-D*P(s)
                for j,P in enumerate((H,K1,K2)))
        den=W[1]-x*W[0]
        num=W[2]-x*W[1]
        C0=sum(G[j]*num**j*den**(3-j) for j in range(4))
        v2=syl(K,J,C0,3,3)
        assert v2!=K(0)
        o2.append(norm(v2,degree))
    assert all(o2) and len(o2)==2
    return o1,prod(o2)%p

for p in (202751,202987):
    labels=E.set_prime(p,direct)
    RR.init(E,p,(0,1))
    records=[]
    n=0
    for a,b,c,r in permutations(labels,4):
        vals=[]
        for K,V,ts,ds,d in openings(a,b,c,r):
            n+=d
            vals.append(gap_conditions(K,V,ts,ds,tuple(K(u) for u in labels if u not in (a,b,c,r)),d))
        records.append(tuple(prod(row)%p for row in zip(*vals)))
    assert len(records)==360
    print(p,"360 ordered quads;",n,"residue roots and",2*n,
          "fifth contacts; outside-first and outside-second norm products",
          *(prod(v)%p for v in zip(*records)))
