#!/usr/bin/env python3
"""Symbolic r,u ingress plus two literal actual 72-read moved real fixtures."""
from hashlib import sha256
from pathlib import Path
from types import ModuleType
import exact_early  # exact Q(r,u) receipt, independent of scalar attachment

R=Path(__file__).resolve().parents[1]
p=R/"dirk14-null-restore-fifth-delay-moving-scalar"
m=p/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="a466cbc8d24f4159d506ccc635ef81df2b3f0c864c5d77a515940c9b7ad05e79"
for ln in m.read_text().splitlines():
    h,f=ln.split(maxsplit=1)
    assert sha256((p/f).read_bytes()).hexdigest()==h
path=p/"circuit.py"
s=path.read_text().split('t=symbols("t")',1)[0]
start="r,u,z=rat(1,2),rat(1,5),rat(7,11)"
pre,body=s.split(start,1)
body,after=body.split("def ingress(v,es,ds):\n",1)
rows=body.split("la=3*(r-1)*(r-2)",1)[1]
rows='''z=-r*u*(r+u)/(r*r-4*r*u+u*u)
hr=r**3/(36*(r-1))
hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
hz=-r**3*u**3*(r+u)**2*(2*r-u)*(5*r*r-14*r*u+5*u*u)/(36*(r-1)*(r*r-4*r*u+u*u)**4)
la=3*(r-1)*(r-2)'''+rows
prog=pre+"def ingress(r,u,v,es,ds):\n"+"\n".join("    "+r for r in rows.rstrip().splitlines())+"\n"+after
n=ModuleType("actual_moving_inputs");n.__file__=str(path)
exec(compile(prog,str(path),"exec"),n.__dict__)
n.ctx.dps=175

def case(rs,us):
    d=lambda s:n.D(n.B(s))
    dr,du=d(rs),d(us)
    h=n.ingress(dr,du,d("87/100"),-1,1)
    y=[t.v for t in h.Y]
    assert len(y)==8 and y[1]==y[-1]==1
    labs=y[:-1]
    assert all(abs(a-b)>n.B("1/100")for j,a in enumerate(labs)for b in labs[:j])
    assert all(abs(t.v)>n.B("1e-4")for t in h.height)
    assert h.Y[2] is dr and h.Y[3] is du
    assert 0 in h.A[6][-1].v and [len(a)for a in h.A]==list(range(1,9))
    print("Actual r,u =", rs,us,": all 72 literal reads, seven distinct labels, six live pooled heights, exact zero seventh self.")
    return h
if __name__=="__main__":
    case("501/1000","1/5")
    case("1/2","201/1000")
