#!/usr/bin/env python3
"""Exact causal exterior-mean reduction and the true fourth signed norm."""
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
T=(b**3/6-U)/(b-1); de=b/2-T/b
L4=lambda r:fit(ts[:2],(3*a/2,a+b+b**3*(b-2)/(12*U)),r)
H=lambda r:fit(ts[:2],(a/2,de+T*e/U),r)
Y=solve(ts,(c*c/2,c**3/3+V,c**4/4+V*L4(c))); D=(e,U,V)
F=sum(y*d for y,d in zip(Y,D))-V*H(c)
L5=lambda r:fit(ts,(9*a/5,(T+de*b**4-b**5/5)/U,(sum(t**4*w for t,w in zip(ts,Y))-c**5/5)/V),r)
K1=lambda r:fit(ts,(a/2,(T*e+de*b*U)/U,sum(t*w*d for t,w,d in zip(ts,Y,D))/V),r)
g=lambda x:solve(T4,(Rat(0),Rat(1),L4(x),L5(x)))
m=solve(T4,(z*z/2,z**3/3,z**4/4,z**5/5))
M0=sum(d*(t-z)*w for d,t,w in zip(D,ts,m))
M1=sum(d*t*(t-z)*w for d,t,w in zip(D,ts,m))
B1=sum(d*(t-z)*w for d,t,w in zip(D,ts,g(z)))-(K1(z)-z*H(z))
W=-M0/B1; X=M1/M0
def pcheck(k,factor):
    q,r=divmod(k,factor)
    assert r.is_zero()
    return q
for k in (M0,M1): assert k.n.degrees()[4]<=5 and k.d.degrees()[4]==0
for k in (M0,M1): assert pcheck(k.n,Z**3).degrees()[4]<=2
assert X.n.degrees()[4]<=2 and X.d.degrees()[4]<=2
Y4=tuple(mm+W*gg for mm,gg in zip(m,g(z)))
Fj=sum(d*w for d,w in zip(D+(W,),Y4))-W*H(z)
G=pcheck(Fj.n,(Z-1)*(B-Z)*Z**3)
assert G.degrees()==(15,17,5,5,4)
M=det(F.n,G,3,2,5)
L=B**3*(B-2)*(Cc-1)-6*(2*B-1)*(B-Cc)*Um
assert coeff(F.n,3,2)==-B*(B-1)*L/12
guards=(B-6*Um)*L*B**2*(B**2-6*Um)**2*Um**3*(B**3-6*Um)**3*(Cc-Z)**4*(B-1)**7*(Cc-1)**10*(B-Cc)**10*Cc**12
N=pcheck(M,guards)
k,fs=N.factor()
assert k and len(fs)==1 and fs[0][1]==2
Q=fs[0][0]
assert Q.degrees()==(8,2,3,0,2) and N==k*Q**2
obj={key:[[list(map(int,ix)),int(v.numerator),int(v.denominator)] for ix,v in sorted(w.to_dict().items())]
     for key,w in (('F',F.n),('L',L),('R',Q))}
data=dumps(obj,sort_keys=True,separators=(',',':'))+'\n'
out=here/'coeffs.json'
assert out.read_text()==data
print("Exact actual fourth norm: moving pair satisfies explicit quadratic or one of the protected second-ratio specializations.")

