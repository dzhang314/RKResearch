#!/usr/bin/env python3
"""Exact pre-copy three proper and exterior eliminants, normalized by first proper."""
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from sys import argv
from json import dumps
assert argv[1:] in ([],['direct'])
direct0=bool(argv[1:]); here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-fourth-copy-no-prior-clock-locus'))
src=next(r/name/'formal.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
         sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
data=src.read_text()
assert data.count('\nP=Rat(1);')==1 and data.count('("a","b","x","u")')==1
exec(data.split('\nP=Rat(1);')[0].replace('("a","b","x","u")','("b","c","u","v","x")').replace('ar,br,xr,ur=C.gens()','ar,br,xr,ur,vr=C.gens()'))
assert direct==direct0
B,Cc,Um,Vm,X=C.gens()
a=Rat(1); b,c,U,V,x=map(Rat,(B,Cc,Um,Vm,X)); ts=(a,b,c); e=Rat(1)/6
z=Rat(0)
def solve(ts,rhs):
    if not direct:return row(ts,rhs)
    n=len(ts); mat=[[t**i for t in ts]+[rhs[i-1]] for i in range(1,n+1)]
    for i in range(n):
        u=1/mat[i][i]; mat[i]=[q*u for q in mat[i]]
        for j in range(n):
            if j==i:continue
            h=mat[j][i]; mat[j]=[r-h*s for r,s in zip(mat[j],mat[i])]
    return tuple(r[-1] for r in mat)
def det(f,g,i,m,n):
    assert f.degrees()[i]==m and g.degrees()[i]==n
    if not direct:return f.resultant(g,i)
    Z=C.constant(0)
    def coeff(s,r):
        return C.from_dict({tuple(j if k!=i else 0 for k,j in enumerate(ix)):v
                            for ix,v in s.to_dict().items() if ix[i]==r})
    h,k=tuple(tuple(coeff(s,r) for r in range(d,-1,-1)) for s,d in ((f,m),(g,n)))
    M=[(Z,)*j+h+(Z,)*(n-1-j) for j in range(n)]+[(Z,)*j+k+(Z,)*(m-1-j) for j in range(m)]
    q=[C.constant(1)]+[Z]*((1<<(m+n))-1)
    for k in range(1,1<<(m+n)):
        ix=[i for i in range(m+n) if k>>i&1]
        r=len(ix)-1
        q[k]=sum((-1)**(r-j)*M[r][i]*q[k^(1<<i)] for j,i in enumerate(ix))
    return q[-1]
T=(b**3/6-U)/(b-a); de=b/2-T/b
l=lambda r:fit(ts[:2],(3*U/2,U*(1+b)+b**3*(b-2)/12),r)
h=lambda r:fit(ts[:2],(U/2,U*de+e*T),r)
Y=solve(ts,(U*c*c/2,U*(c**3/3+V),U*c**4/4+V*l(c))); D=(e,U,V)
F=sum(t*d for t,d in zip(Y,D))-V*h(c)
L5=fit(ts,(9*U*V/5,V*(T+de*b**4-b**5/5),sum(t**4*w for t,w in zip(ts,Y))-U*c**5/5),x)
K1=fit(ts,(U*V/2,V*(T*e+de*b*U),sum(t*w*d for t,w,d in zip(ts,Y,D))),x)
g=solve(ts,(z,U*V,V*l(x)))
Q=L5-sum(t**4*w for t,w in zip(ts,g))
E=K1-x*V*h(x)-sum(w*d*(t-x) for w,d,t in zip(g,D,ts))
for p in (F.d,Q.d,E.d):assert p.degrees()[2:]==(0,0,0)
Rs=det(Q.n,E.n,4,2,2)
out=Um*Cc*Vm**2*(Cc-1)**2*(B-1)**2*(B-Cc)**2*B**4
Dr,rest=divmod(Rs,out)
assert rest.is_zero() and Dr.degrees()==(14,15,4,4,0)
Y1=det(F.n,Dr,3,2,4)
L=B**3*(B-2)*(Cc-1)-6*(2*B-1)*(B-Cc)*Um
v2=C.from_dict({(i,j,k,0,l):a for (i,j,k,h,l),a in F.n.to_dict().items() if h==2})
assert v2==-B*(B-1)*L/12
out=B**2*Um**4*(Cc-1)**8*(B-Cc)**8*(B-1)**10*Cc**12*L**2
J,rest=divmod(Y1,out)
assert rest.is_zero() and J.degrees()==(16,6,6,0,0)
u,ff=J.factor()
assert u and len(ff)==1 and ff[0][1]==2
H=ff[0][0]
assert H.degrees()==(8,3,3,0,0) and J==u*H**2
s={k:[[list(map(int,ix)),int(v.numerator),int(v.denominator)] for ix,v in sorted(w.to_dict().items())]
   for k,w in (('F',F.n),('Q',Q.n),('E',E.n),('D',Dr),('L',L),('H',H))}
p=here/'coeffs.json'
assert p.read_text()==dumps(s,sort_keys=True,separators=(',',':'))+'\n'
print("Exact ghost-first factors: the fully paid pre-copy eliminated second ratio lies in a fixed linear or cubic.")

