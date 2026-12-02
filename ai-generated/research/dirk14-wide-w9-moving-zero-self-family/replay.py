#!/usr/bin/env python3
"""Exact quartic-shape relation, live ingress Jacobian and moved 80-read example."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from types import ModuleType
from sympy import Poly,QQ,Rational,diff,expand,integrate,symbols
from sympy.polys.fields import field
import sys

R=Path(__file__).resolve().parents[1]
p=R/"dirk14-wide-w9-exact-return"
m=p/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="bda39bcd5c31a3b6ddaccc7a06bd6b1cab5b269d7a894dac08a315dc7d5a44d1"
for l in m.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((p/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(p))
from fieldshape import early,ingress,gates
sp=spec_from_file_location("original_exact_eight",p/"replay.py")
old=module_from_spec(sp);sp.loader.exec_module(old)

def symbolic():
    x,a,b,c,h,j,k,L=symbols("x a b c h j k L")
    J=lambda f:Poly(f,x).integrate().as_expr()
    p=h*x+j*x**2+k*x**3+L*x**4
    V=a*x*x+b*x+c
    s=expand((J(p)-p*V)/(-a*L))
    assert Poly(s,x).LC()==1
    r=expand(x*x*p-L*s)
    assert Poly(r,x).degree()==5
    assert expand(a*r-J(p)+(b*x+c)*p)==0
    assert expand(a*J(r)-(x-c)*J(p)+(b+1)*J(x*p))==0
    print("Exact quartic-height primitive identity, with the actual polynomial degree cancellation.")

def live_jacobian():
    E,S,T,G,sroot=ingress()
    F,s,t=field("s,t",QQ)
    ss,tt=symbols("s t")
    f4,f7,*_=early(F,s,t)
    def ev(p):
        return sum((E.from_sympy(c)*S**i*T**j for (i,j),c in Poly(p,ss,tt).terms()),E.zero)
    P=[]
    for ff in (f4,f7):
        N=ff.numer.as_expr();D=ev(ff.denom.as_expr())
        assert D and not ev(N)
        P.append([ev(diff(N,x))/D for x in (ss,tt)])
    assert P[0][0]*P[1][1]-P[0][1]*P[1][0]
    print("Both original ingress equations have an exact live (h_z,h_v) Jacobian on the real degree-nine root.")

def moved():
    p0=p/"fieldshape.py"
    s=p0.read_text()
    def edit(t,a,b):
        assert t.count(a)==1,a
        return t.replace(a,b)
    s=edit(s,"q(7,10),q(87,100)","q(701,1000),q(87,100)")
    s=edit(s,"Q('-.0542')<u[0]<u[1]<Q('-.0541')","Q('-.058')<u[0]<u[1]<Q('-.055')")
    n=ModuleType("moved_exact_shape");n.__file__=str(p0)
    exec(compile(s,n.__file__,"exec"),n.__dict__)
    p0=p/"replay.py"
    t="def physical("+p0.read_text().split("def physical(",1)[1].split("\ndef proof",1)[0]
    for a,b in (
        ('B("1.6002")<cast(scale)<B("1.6003")','B("1.6007")<cast(scale)<B("1.6009")'),
        ('B(".164")<cast(row[6][-1])<B(".165")','B(".161")<cast(row[6][-1])<B(".162")'),
        ('B(".029")for i,x in enumerate(a)','B(".033")for i,x in enumerate(a)'),
        ('(1.6002,1.6003)','(1.6007,1.6009)'),
        ('label gaps >.029','label gaps >.033'),
    ):
        t=edit(t,a,b)
    m=old.__dict__.copy()
    exec(compile(t,str(p0),"exec"),m)
    K,Y,*_=m["physical"](*n.gates())
    q=K.from_sympy
    assert Y[4]/Y[2]==q(Rational(701,500))
    print("Different exact physical shape ratio z/r = 701/500; no imported scalar attachment.")

def proof():
    symbolic()
    live_jacobian()
    moved()

if __name__=="__main__":
    proof()
