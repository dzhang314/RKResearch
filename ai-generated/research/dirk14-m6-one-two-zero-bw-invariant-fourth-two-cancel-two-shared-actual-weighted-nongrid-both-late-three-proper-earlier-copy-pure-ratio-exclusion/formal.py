#!/usr/bin/env python3
"""Exact actual fourth contact for a pure second or third, independently of the later copy."""
from hashlib import sha256
from json import dumps
from os import environ,pathsep
from pathlib import Path
from sys import argv
assert argv[1:] in ([],['direct'])
direct0=bool(argv[1:]); here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-fourth-copy-no-prior-clock-locus'))
src=next(r/name/'formal.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
         sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
data=src.read_text()
assert data.count('\nP=Rat(1);')==1 and data.count('("a","b","x","u")')==1
exec(data.split('\nP=Rat(1);')[0].replace('("a","b","x","u")','("b","c","u","v","z")').replace('ar,br,xr,ur=C.gens()','ar,br,xr,ur,vr=C.gens()'))
assert direct==direct0
B,Cc,Um,Vm,Z=C.gens()
a=Rat(1); b,c,U,V,z=map(Rat,(B,Cc,Um,Vm,Z)); ts=(a,b,c); T4=ts+(z,); e=a/6
def solve(ts,rhs):
    if not direct:return row(ts,rhs)
    n=len(ts); mat=[[t**i for t in ts]+[rhs[i-1]] for i in range(1,n+1)]
    for i in range(n):
        u=1/mat[i][i]; mat[i]=[q*u for q in mat[i]]
        for j in range(n):
            if j==i:continue
            h=mat[j][i]; mat[j]=[r-h*s for r,s in zip(mat[j],mat[i])]
    return tuple(r[-1] for r in mat)
def coeff(s,i,r):
    return C.from_dict({tuple(j if k!=i else 0 for k,j in enumerate(ix)):v
                        for ix,v in s.to_dict().items() if ix[i]==r})
def det(f,g,i,m,n):
    assert f.degrees()[i]==m and g.degrees()[i]==n
    if not direct:return f.resultant(g,i)
    z=C.constant(0)
    h,k=tuple(tuple(coeff(s,i,r) for r in range(d,-1,-1)) for s,d in ((f,m),(g,n)))
    M=[(z,)*j+h+(z,)*(n-1-j) for j in range(n)]+[(z,)*j+k+(z,)*(m-1-j) for j in range(m)]
    q=[C.constant(1)]+[z]*((1<<(m+n))-1)
    for k in range(1,1<<(m+n)):
        ix=[i for i in range(m+n) if k>>i&1]
        r=len(ix)-1
        q[k]=sum((-1)**(r-j)*M[r][i]*q[k^(1<<i)] for j,i in enumerate(ix))
    return q[-1]
def early(U,V):
    T=(b**3/6-U)/(b-1); de=b/2-T/b
    L4=lambda r:fit(ts[:2],(3*a/2,a+b+b**3*(b-2)/(12*U)),r)
    H=lambda r:fit(ts[:2],(a/2,de+T*e/U),r)
    Y=solve(ts,(c*c/2,c**3/3+V,c**4/4+V*L4(c))); D=(e,U,V)
    F=sum(y*d for y,d in zip(Y,D))-V*H(c)
    return T,de,L4,H,Y,D,F
def constant(f,g):
    q,r=divmod(f,g)
    assert r.is_zero() and set(q.to_dict())=={(0,0,0,0,0)} and q.leading_coefficient()
fp=early(U,c**3/6)[-1]
constant(fp.n,Cc**3*(1-Cc)*(B**3-6*Um)*(B*B*(B-3*Cc+B*Cc)+6*(2-3*B+2*Cc)*Um))
G=solve(ts,(Rat(0),Rat(1),3*c/2))[-1]
a0=((1,1,1,5),(1,1,0,-10),(1,0,2,-2),(0,1,1,5),(0,0,2,-2))
b0=((2,2,1,4),(2,2,0,1),(2,1,2,2),(2,1,1,-15),(2,0,2,-6),
   (1,2,2,-9),(1,2,1,8),(1,2,0,1),(1,1,2,34),(1,1,1,-15),
   (1,0,2,-6),(0,2,2,-9),(0,2,1,4),(0,1,2,2))
for k,(U,V) in enumerate(((b**3/6,c**3/6-c/(4*G)),(-b**2*(b-3*c+b*c)/(6*(2-3*b+2*c)),c**3/6))):
    T,de,L4,H,Y,D,F=early(U,V); assert F==0
    L5=lambda r:fit(ts,(9*a*a/5,(T+de*b**4-b**5/5)/U,(sum(t**4*w for t,w in zip(ts,Y))-c**5/5)/V),r)
    K1=lambda r:fit(ts,(a/2,(T*e+de*b*U)/U,sum(t*w*d for t,w,d in zip(ts,Y,D))/V),r)
    m=solve(T4,(z*z/2,z**3/3,z**4/4,z**5/5))
    g=solve(T4,(Rat(0),Rat(1),L4(z),L5(z)))
    A=sum(d*(t-z)*w for d,t,w in zip(D,ts,m))
    B1=sum(d*(t-z)*w for d,t,w in zip(D,ts,g))-(K1(z)-z*H(z))
    bb,cc=(B,Cc) if k==0 else (Cc,B)
    def target(rules,degree):
        assert all(i+j+k<=degree for i,j,k,v in rules)
        return sum(v*bb**i*cc**j*Z**k for i,j,k,v in rules)
    constant(A.n,Z**3*target(a0,3))
    constant(B1.n,target(b0,5))
    W=-A/B1
    Fj=sum(d*(u+W*v) for d,u,v in zip(D+(W,),m,g))-W*H(z)
    expected=cc*(Cc-Z)*(B-Z)*(1-Z)*(1+bb)*Z**3*(bb*cc-Z*(4*bb-cc*(1+bb)))**2
    constant(Fj.n,expected)
print("Actual source factors in both pure-ratio cases, including homogeneous singular-pivot and negative-clock factors.")

