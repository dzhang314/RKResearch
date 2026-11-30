#!/usr/bin/env python3
"""Exact two-parameter late theta. All three removed points are actual B-pair zeros."""
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations,permutations
from math import prod
from os import environ,pathsep
from pathlib import Path

HERE=Path(__file__).resolve().parent
NAME="dirk14-m5-zero-pool-grid-escape-early-theta-exclusion"
DIGEST="f27c06906ade1590e7ac3a5aa5b09619dd1c0f840a8c9f461601034bd499e5d3"
ROOTS=[Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(pathsep)]
parent=next(r/NAME for r in ROOTS if (r/NAME/"SHA256SUMS").is_file()
            and sha256((r/NAME/"SHA256SUMS").read_bytes()).hexdigest()==DIGEST)
for row in (parent/"SHA256SUMS").read_text().splitlines():
    d,n=row.split(maxsplit=1);obj=Path(n.removeprefix("*"));assert obj.name==str(obj)
    assert sha256((parent/obj).read_bytes()).hexdigest()==d
spec=spec_from_file_location("early_replay_helpers",parent/"replay.py")
early=module_from_spec(spec)
spec.loader.exec_module(early)
b=early.b
A,M,C=early.A,early.M,early.C
try:
    from flint import nmod_mpoly_ctx
except ImportError:
    nmod_mpoly_ctx=None

EXPECT={202751:(112847,141618,141972,12253,12692),
        202987:(76128,116956,183766,47539,110743)}

@lru_cache(maxsize=40000)
def integral(f,y,p):
    return b.primitive(f,y,p)

def prefix(nodes,i,p):
    return early.prefix(nodes,i,p)

def profile(nodes,theta,p):
    a=nodes[0]
    def r(y):return [0,y%p,y*y%p]
    C2=A(C(a**3*b.inv(6,p),p),M(r(a),theta*(theta-a),p),p)
    C3=A(A(M(C2,a,p),C(a**4*b.inv(12,p),p),p),
         M(r(a),theta**2*(theta-a),p),p)
    B=[[1,0,0]]
    T={4:[],5:[],6:[]}
    def fix(j,y):return [0,0,theta**4*y*y%p] if j==4 else [0,0,0]
    def at(j,y):
        if j<=3:
            c=[0,0,0] if j==1 else C2 if j==2 else C3
            return A(c,M(r(y),-theta**j,p),p)
        if len(T[j])==j-2:
            raw=early.evaluate(T[j],nodes[:len(T[j])],y,p)
        else:
            i=nodes.index(y)
            assert i<len(T[j])
            raw=T[j][i]
        return A(raw,M(fix(j,y),-1,p),p)
    def partial(f,y,k):
        z=[0,0,0]
        for j in range(1,min(k,len(f))):
            if f[j]:z=A(z,M(at(j,y),f[j],p),p)
        return z
    def response(f,y):return partial(f,y,len(f))
    for i,y in enumerate(nodes[:5]):
        q=prefix(nodes,i+1,p)
        for j in range(max(3,i+2),7):
            f=[0]*(j-i-2)+q
            assert len(f)==j+1 and f[-1]==1
            val=integral(tuple(f),y,p)
            z=partial(f,y,j)
            if len(B)==i:
                assert val
                B.append(M(A(z,at(j,y),p),-b.inv(val,p),p))
            elif j>=4:
                assert len(T[j])==i
                T[j].append(A(fix(j,y),M(A(z,M(B[i],val,p),p),-1,p),p))
            else:
                assert not any(A(A(z,at(j,y),p),M(B[i],val,p),p))
    assert len(B)==5 and [len(T[j]) for j in (4,5,6)]==[2,3,4]
    return B,response

def bv(A):
    return {ij:x for ij,x in zip(((0,0),(1,0),(0,1)),A) if x}
def add2(P,Q,p):
    out=dict(P)
    for k,v in Q.items():
        val=(out.get(k,0)+v)%p
        if val:out[k]=val
        elif k in out:del out[k]
    return out
def mul2(P,Q,p):
    out={}
    for (i,j),v in P.items():
        for (k,l),w in Q.items():
            q=(i+k,j+l)
            out[q]=(out.get(q,0)+v*w)%p
    return {q:v for q,v in out.items() if v}
def scale2(P,h,p):
    h%=p
    return {q:v*h%p for q,v in P.items()} if h else {}
def ev2(P,s,t,p):
    return sum(v*pow(s,i,p)*pow(t,j,p) for (i,j),v in P.items())%p
def t_polynomial(P,s,cap,p):
    vals=[0]*(cap+1)
    ups=[pow(s,i,p) for i in range(cap+1)]
    for (i,j),v in P.items():
        assert i+j<=cap
        vals[j]=(vals[j]+v*ups[i])%p
    return vals

def head_fit(nodes,indices,B,R,weight,p,cache):
    m=max(indices)+1
    ps=[]
    for j in range(m):
        v={(0,0):1}
        for k in range(m):
            if k!=j:v=mul2(v,bv(B[k]),p)
        ps.append(v)
    result={}
    for i in indices:
        y=nodes[i]
        den=b.inv(prod(y-nodes[k] for k in indices if k!=i),p)
        num={}
        for j in range(i+1):
            if not weight(nodes[j])%p:continue
            f,J=cache[i,j]
            v=bv(A(M(B[i],J,p),R(f,y),p))
            z=scale2(mul2(v,ps[j],p),weight(nodes[j]),p)
            num=add2(num,z,p)
        result=add2(result,scale2(num,den,p),p)
    return result

def determinant(A,p,flint=False):
    val=b.bareiss(A)%p
    if flint and b.nmod_mat is not None:
        assert int(b.nmod_mat(A,p).det())==val
    return val

def matrix_sylvester(f,g,m,n):
    assert len(f)<=m+1 and len(g)<=n+1
    a=[b.cf(f,j) for j in range(m,-1,-1)]
    z=[b.cf(g,j) for j in range(n,-1,-1)]
    mat=[[0]*j+a+[0]*(n-1-j) for j in range(n)]
    mat.extend([0]*j+z+[0]*(m-1-j) for j in range(m))
    return mat

def interpolated_integer(values,p):
    # Newton finite differences at consecutive integers, exact mod prime.
    d=values[:]
    res=[]
    basis=[1]
    fact=1
    for k in range(len(values)):
        res=b.add(res,b.smul(basis,d[0]*b.inv(fact,p),p),p)
        d=[(v-u)%p for u,v in zip(d,d[1:])]
        basis=b.mul(basis,[-k%p,1],p)
        fact=fact*(k+1)%p
    assert all(b.ev(res,k,p)==v for k,v in enumerate(values))
    return res

def eta_resultant(F,G,m,n,p):
    bound=m*n
    L=[]
    for s in range(bound+1):
        f=t_polynomial(F,s,m,p)
        g=t_polynomial(G,s,n,p)
        L.append(determinant(matrix_sylvester(f,g,m,n),p))
    R=interpolated_integer(L,p)
    if nmod_mpoly_ctx is not None:
        ctx=nmod_mpoly_ctx.get(('s','t'),p)
        U,V=ctx.from_dict(F),ctx.from_dict(G)
        # When the leading eta degrees do not fall, FLINT has exactly
        # the same nominal Sylvester size. Row padding is still checked
        # by the stdlib determinant at every integer sample above.
        if U.degrees()[1]==m and V.degrees()[1]==n:
            W=U.resultant(V,'t')
            s=[0]*(W.degrees()[0]+1) if W else []
            for (i,j),c in W.terms():
                assert not j
                s[i]=int(c)
            assert R==s
    return R

def divide_linear(F,r,p):
    assert b.ev(F,r,p)==0
    v=F[:]
    out=[0]*max(0,len(v)-1)
    for j in range(len(out)-1,-1,-1):
        out[j]=v[j+1]
        v[j]=(v[j]+r*out[j])%p
    assert not v or not v[0]
    out=b.trim(out)
    assert b.mul(out,[-r%p,1],p)==F
    if b.nmod_poly is not None:
        q,s=divmod(b.nmod_poly(F,p),b.nmod_poly([-r%p,1],p))
        assert not s and [int(c) for c in q]==out
    return out

def affine_solve(x,y,p):
    # x0+x1*s+x2*t=0 and y0+y1*s+y2*t=0.
    d=determinant([x[1:],y[1:]],p,True)
    assert d
    s=(x[2]*y[0]-x[0]*y[2])*b.inv(d,p)%p
    t=(x[0]*y[1]-x[1]*y[0])*b.inv(d,p)%p
    assert not (x[0]+x[1]*s+x[2]*t)%p and not (y[0]+y[1]*s+y[2]*t)%p
    return s,t,d

def run(p,want):
    roots,_=b.fixed_roots(p)
    assert p>20
    counts=[0]*5
    products=[1]*5
    def bump(k,d):
        assert d
        counts[k]+=1
        products[k]=products[k]*d%p
    for nodes in permutations(roots):
        cache={}
        for i in range(5):
            for j in range(i+1):
                f=b.anchored_cardinal(nodes,i,j,p)
                cache[i,j]=f,integral(tuple(f),nodes[i],p)
        f3,f4,f5=[prefix(nodes,k,p) for k in (3,4,5)]
        for k,f in zip((3,4,5),(f3,f4,f5)):
            assert all(integral(tuple(f),y,p) for y in nodes[:k])
        a=nodes[0]
        for theta in (*nodes[3:],1):
            B,R=profile(nodes,theta,p)
            for rho in (*nodes[4:],1):
                rows=[R([0]*j+f3,rho) for j in range(3)]
                bump(0,determinant(rows,p,True))
            F=head_fit(nodes,(0,1,2,3),B,R,lambda y:1,p,cache)
            G=head_fit(nodes,(0,1,2,3),B,R,lambda y:y-a,p,cache)
            for rho in (nodes[5],1):
                s,t,d=affine_solve(R(f4,rho),R([0]+f4,rho),p)
                bump(1,d)
                bump(2,ev2(F,s,t,p) or ev2(G,s,t,p))
            K=head_fit(nodes,(0,1,2,4),B,R,lambda y:1,p,cache)
            pts=[affine_solve(B[i],B[j],p) for i,j in combinations(range(1,4),2)]
            assert len({s for s,t,d in pts})==3
            for s,t,d in pts:
                assert not any(ev2(f,s,t,p) for f in (F,G,K))
            q=eta_resultant(F,G,4,3,p)
            r=eta_resultant(F,K,4,5,p)
            assert len(q)==13 and len(r)<=21
            for s,t,d in pts:
                q=divide_linear(q,s,p)
                r=divide_linear(r,s,p)
            bump(3,determinant(matrix_sylvester(q,r,9,17),p,True))
            for s,t,d in pts:
                f=divide_linear(b.trim(t_polynomial(F,s,4,p)),t,p)
                g=divide_linear(b.trim(t_polynomial(G,s,3,p)),t,p)
                bump(4,determinant(matrix_sylvester(f,g,3,2),p,True))
    assert counts==[8640,5760,5760,2880,8640]
    assert tuple(products)==want,(p,counts,products)
    print(f"{p}: {counts[0]} head-four products {products[0]}; "
          f"{counts[1]} head-five solve / fit products {products[1]}/{products[2]}.",flush=True)
    print(f"  {counts[3]} padded (9,17) products {products[3]}; "
          f"{counts[4]} forbidden intersection fibers, padded (3,2) products {products[4]}.",flush=True)

if __name__=="__main__":
    for p,want in EXPECT.items():run(p,want)
    print("Exact Bareiss and integer-sample resultant interpolation agree"
          + (" with independent FLINT multivariate resultants." if nmod_mpoly_ctx is not None else "."))
