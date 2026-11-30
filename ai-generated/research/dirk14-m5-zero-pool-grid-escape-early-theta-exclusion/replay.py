#!/usr/bin/env python3
"""Exact first-three overlap clock repairs; no false affine head cap."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import permutations
from math import prod
from os import environ,pathsep
from pathlib import Path

HERE=Path(__file__).resolve().parent
NAME="dirk14-m5-offgrid-singleton-correction-exclusion"
DIGEST="c8bf781ca72edd1cb62d19e2c7932bab699d732c96c6b81343eab6d78b3b069f"
ROOTS=[Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(pathsep)]
parent=next(r/NAME for r in ROOTS if (r/NAME/"SHA256SUMS").is_file()
            and sha256((r/NAME/"SHA256SUMS").read_bytes()).hexdigest()==DIGEST)
for row in (parent/"SHA256SUMS").read_text().splitlines():
    d,n=row.split(maxsplit=1);obj=Path(n.removeprefix("*"));assert obj.name==str(obj)
    assert sha256((parent/obj).read_bytes()).hexdigest()==d
spec=spec_from_file_location("fixed_scalar_helpers",parent/"replay.py")
b=module_from_spec(spec)
spec.loader.exec_module(b)

EXPECT={202751:(170441,202574,171063,165729,195707),
        202987:(22901,166822,147763,127967,62395)}

def A(u,v,p):return [(x+y)%p for x,y in zip(u,v)]
def M(u,c,p):return [x*c%p for x in u]
def C(c,p):return [c%p,0,0]
def prefix(nodes,i,p):
    return b.product(([-y,1] for y in (0,*nodes[:i])),p)
def evaluate(L,xs,y,p):
    if y in xs:return L[xs.index(y)]
    z=[0,0,0]
    for i,x in enumerate(xs):
        v=prod(y-u for u in xs if x!=u)*b.inv(prod(x-u for u in xs if x!=u),p)%p
        z=A(z,M(L[i],v,p),p)
    return z

def profile(nodes,theta,mode,p):
    # Coefficients of 1, sigma, eta; disable only the analytically removed parameters.
    assert mode in (0,1,2)
    a=nodes[0]
    def r(y):return [0,(y%p if mode>=1 else 0),(y*y%p if mode==2 else 0)]
    C2=A(C(a**3*b.inv(6,p),p),M(r(a),theta*(theta-a),p),p)
    C3=A(A(M(C2,a,p),C(a**4*b.inv(12,p),p),p),
         M(r(a),theta**2*(theta-a),p),p)
    B=[[1,0,0]]
    T={4:[],5:[]}
    def fix(j,y):return [0,0,theta**4*y*y%p] if (j==4 and mode==2) else [0,0,0]
    def at(j,y):
        if j<=3:
            c=[0,0,0] if j==1 else C2 if j==2 else C3
            return A(c,M(r(y),-theta**j,p),p)
        if len(T[j])==j-2: raw=evaluate(T[j],nodes[:len(T[j])],y,p)
        else:
            i=nodes.index(y);assert i<len(T[j])
            raw=T[j][i]
        return A(raw,M(fix(j,y),-1,p),p)
    def partial(f,y,k):
        acc=[0,0,0]
        for j in range(1,min(len(f),k)):
            if f[j]:acc=A(acc,M(at(j,y),f[j],p),p)
        return acc
    def response(f,y):return partial(f,y,len(f))
    for i,y in enumerate(nodes[:4]):
        base=prefix(nodes,i+1,p)
        for j in range(max(3,i+2),6):
            f=[0]*(j-i-2)+base
            assert len(f)==j+1 and f[-1]==1
            J=b.primitive(f,y,p)
            z=partial(f,y,j)
            if len(B)==i:
                assert J
                B.append(M(A(z,at(j,y),p),-b.inv(J,p),p))
            elif j>=4:
                assert len(T[j])==i
                T[j].append(A(fix(j,y),M(A(z,M(B[i],J,p),p),-1,p),p))
            else:
                assert not any(A(A(z,at(j,y),p),M(B[i],J,p),p))
    assert len(B)==4 and [len(T[j]) for j in (4,5)]==[2,3]
    return B,response

def scalar_pol(q):
    assert q[2]==0
    return b.trim(q[:2])

def head_fit(nodes,B,R,weight,p):
    out=[]
    B=[scalar_pol(q) for q in B]
    for i,y in enumerate(nodes[:4]):
        num=[]
        for j in range(i+1):
            f=b.anchored_cardinal(nodes,i,j,p)
            z=b.add(b.smul(B[i],b.primitive(f,y,p),p),scalar_pol(R(f,y)),p)
            z=b.mul(z,b.product((B[k] for k in range(4) if k!=j),p),p)
            num=b.add(num,b.smul(z,weight(nodes[j]),p),p)
        den=b.inv(prod(y-z for z in nodes[:4] if y!=z),p)
        out=b.add(out,b.smul(num,den,p),p)
    assert len(out)<=5
    return out

def determinant(mat,p):
    r=b.bareiss(mat)%p
    if b.nmod_mat is not None:assert int(b.nmod_mat(mat,p).det())==r
    return r

def sylvester44(f,g,p):
    assert len(f)<=5 and len(g)<=5
    a=[b.cf(f,i) for i in range(4,-1,-1)]
    z=[b.cf(g,i) for i in range(4,-1,-1)]
    mat=[[0]*j+r+[0]*(3-j) for r in (a,z) for j in range(4)]
    d=determinant(mat,p)
    if b.nmod_poly is not None and len(f)==len(g)==5:
        assert int(b.nmod_poly(f,p).resultant(b.nmod_poly(g,p)))==d
    return d

def run(p,want):
    roots,_=b.fixed_roots(p)
    A0=A1=B0=B1=B2=1
    count=0
    for nodes in permutations(roots):
        count+=1
        f3=prefix(nodes,3,p)
        assert all(b.primitive(f3,y,p) for y in nodes[:3])
        candidate=(*nodes[3:],1)
        for theta in nodes[:2]:
            B,R=profile(nodes,theta,0,p)
            for rho in candidate:
                vals=[R([0]*k+f3,rho) for k in (0,1)]
                assert all(v[1:]==[0,0] for v in vals)
                d=vals[0][0] or vals[1][0]
                assert d
                A0=A0*d%p
            z=head_fit(nodes,B,R,lambda y:y-theta,p)
            assert len(z)==1 and z[0]
            A1=A1*z[0]%p
        theta=nodes[2]
        B,R=profile(nodes,theta,2,p)
        f2=prefix(nodes,2,p)
        assert all(b.primitive(f2,y,p) for y in nodes[:2])
        for rho in candidate:
            S=[R([0]*k+f2,rho) for k in range(3)]
            d=determinant(S,p)
            assert d
            B0=B0*d%p
        B,R=profile(nodes,theta,1,p)
        for rho in candidate:
            S=[scalar_pol(R([0]*k+f3,rho)) for k in (0,1)]
            d=determinant([[b.cf(f,i) for i in (0,1)] for f in S],p)
            assert d
            B1=B1*d%p
        f=head_fit(nodes,B,R,lambda y:1,p)
        g=head_fit(nodes,B,R,lambda y:y,p)
        d=sylvester44(f,g,p)
        assert d
        B2=B2*d%p
    assert count==720 and (A0,A1,B0,B1,B2)==want,(p,A0,A1,B0,B1,B2)
    print(f"{p}: 1440 fixed first/second repairs, head/final products {A0}/{A1}.",flush=True)
    print(f"  720 third repairs, true quadratic prefix / affine prefix / (4,4) products "
          f"{B0}/{B1}/{B2}.",flush=True)

if __name__=="__main__":
    for p,want in EXPECT.items():run(p,want)
    print("Independent integer Bareiss and modular arithmetic agree"
          + (" with FLINT." if b.nmod_poly is not None else "."))
