#!/usr/bin/env python3
from os import environ,pathsep
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from contextlib import redirect_stdout
from io import StringIO
import runpy,sys

here=Path(__file__).resolve().parent
mode=sys.argv[1]
roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
name="dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-pure-fourth-finite"
pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
parent=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file()
            and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
with redirect_stdout(StringIO()):
    d=runpy.run_path(str(parent/"gate.py"))
P,K=d["P"],d["K"]
x,X,y,V,W2,N2,Kx,k,E,J3,J4,J4x,B0,A,B,res=[d[key] for key in
 ("x","X","y","V","W2","N2","Kx","k","E","J3","J4","J4x","B0","A","B","res")]

assert W2.at(1)==1 and W2.at(y)*y*y==V and W2.at(x)==0 and N2.at(x)*x*x==Kx
Bflat=B.qexact((X-1)*(X-y))
assert len(Bflat.a)==4 and len(A.a)==3
assert res(A,Bflat)*A.at(1)*A.at(y)==res(A,B)!=0

C0=X*((3976*x*x-7154*x+9170)*X**2+(-17676*x*x+29505*x-38875)*X
       +20610*x*x-34093*x+44065)/8050
C1=-((5145*x*x-9555*x+10395)*X**3+(-20433*x*x+34152*x-41835)*X**2
       +(7844*x*x-13125*x+12775)*X+41220*x*x-68186*x+88130)/24150
C2=((930*x*x-2910*x+2400)*X**2+(-14823*x*x+26362*x-32885)*X
       +36599*x*x-61040*x+77225)/24150
C3=((580*x*x-880*x+1085)*X-1569*x*x+2536*x-3155)/4830
assert len(C3.a)==2 and len(C2.a)==3
drop=(621*x*x+52*x+3315)/2605
assert C3.at(drop)==0 and C2.at(drop)
assert res(C3,C2)==(371871723*x*x-609809091*x+786256330)/112678587000

L1=(X-x)*(X-y)/((1-x)*(1-y))
Lx=(X-1)*(X-y)/((x-1)*(x-y))
Ly=(X-1)*(X-x)/((y-1)*(y-x))
count=0
for v in map(K,(-8,-3,-1,F(1,5),2,4,7,11)):
    assert v and (v-1)*(v-x)*(v-y)
    W,N=W2.at(v),N2.at(v)
    p5=(X-v)*(X-y)*X*(X-1)*(X-x)
    J5,J5x=p5.I(),(X*p5).I()
    chi2=W*(B0-v*k*(X-x))+N*Lx
    z=[K(1),x,y,v]
    h=[W*J5x.at(1)/E,N*J5x.at(x)/(E*Kx),W*J5x.at(y)/(E*V),J5x.at(v)/(E*v*v)]
    if mode=="direct":
        chi3=P()
        for i,q in enumerate(z):
            p=P(h[i])
            for j,s in enumerate(z):
                if i!=j:p=p*(X-s)/(q-s)
            chi3+=p
    else:
        base=h[0]*L1+h[1]*Lx+h[2]*Ly
        chi3=base+(h[3]-base.at(v))*(X-1)*(X-x)*(X-y)/((v-1)*(v-x)*(v-y))
    rhs=P([C0.at(v),C1.at(v),C2.at(v),C3.at(v)])*X*X*(X-1)*(X-x)*(X-y)*(X-v)
    assert chi2*J5x-chi3*J5==rhs
    count+=1
print('Reduced fourth collinearity resultant, forbidden extension factor, and genuine 55-tuple cap.')
print(f'Fifth cubic identity at {count} exact fourth parameters (degree bound four); the unique leading drop is quadratic.')
