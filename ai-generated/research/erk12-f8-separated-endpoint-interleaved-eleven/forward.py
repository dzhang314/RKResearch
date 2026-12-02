"""Byte-pinned regular head continued to the specified rational contact pair."""
import runpy
import os
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from kernel import nodal, ev, dot
from flint import fmpq_mat
Z=Q(0);O=Q(1)
def exact_forward():
    r=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
    src=r/'erk-dense-five-four-dirty-contact'/'build.py'
    assert sha256(src.read_bytes()).hexdigest()=='1abf52ccc0333d39e9a5491a28157c33a05fa694931cc048e1482a47677462e1'
    xy=runpy.run_path(str(src))['xy']
    x,y=Q("0.399014362844"),Q("0.184406200811")
    T=O/x; y0=y*T; a=Q(1,4); b=y0*(2*a-O)/(2*((y0+O)*a-y0))
    assert all((a,b,a-b,a-1,b-1,2*a-1,2*b-1,6*a*b-4*a-4*b+3,T-1,T-y0,T-Q(1,2)))
    h=xy(a,T,None,b_fixed=b,prefix=True)
    L,c,d=h['L'],h['c'],h['d']; assert h['y']==y0
    assert all(ev(h['Q'],v,Z)for v in (Z,a,b,O,y0))
    P=nodal([Z,O,y0,Q(1,2)],Q)
    Ip=h['I'](P,T); assert Ip
    mu=-O/(5*a*(2*b-O))-(2*a-O)/a
    J=5*a*(2*b-O)*Ip
    B=[[v**j for v in c]for j in range(4)]+[[w*v**j for w,v in zip(d,c)]for j in range(3)]
    conv=lambda a:fmpq_mat([[str(v)for v in r]for r in a])
    out=conv(B).solve(conv([[v]for v in [T**(j+1)/(j+1)for j in range(4)]+[Z,Z,J]]))
    row=[Q(str(out[i,0]))for i in range(7)]
    assert dot(row,[v**4 for v in c],Z)-T**5/5==mu*J
    L=L+[row]; c=c+[T]; d=d+[Z]
    U=[[x**j for j in range(5)]+[w*x**j for j in range(3)]for x,w in zip(c,d)]
    V=conv(U).inv()
    D=[[T**j*Q(str(V[j,i]))for i in range(8)]for j in range(5)]
    F=[[v/T for v in row]for row in L]
    om=y0**3*(6*y0*y0-15*y0+10)
    nu=-120*Ip
    return F,D,y,x,om,nu
if __name__=='__main__':exact_forward()
