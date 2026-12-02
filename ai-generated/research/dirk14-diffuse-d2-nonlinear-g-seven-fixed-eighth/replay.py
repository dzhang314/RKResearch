#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy,sys
R=Path(__file__).resolve().parents[1]
D=R/"dirk14-diffuse-d2-nonlinear-g-seven-zero-self-seven"
p=D/"SHA256SUMS"
assert sha256(p.read_bytes()).hexdigest()=="19abb123d6b18604e9751c0fbd799cc0b44f12c50df001347f70929d3b4c08ba"
for l in p.read_text().splitlines():
    h,f=l.split(maxsplit=1);assert sha256((D/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(D))
with redirect_stdout(StringIO()) as buf: V=runpy.run_path(str(D/"replay.py"))
assert buf.getvalue()==(D/"expected.txt").read_text()
def vb(*names):return [V[x]for x in names]
B,nz,pe,dot,t,qr,es,F6,rho,ell,ff,eta,T,G,close,sn=vb(
    "B","nz","pe","dot","t7","qr","es","F6","rho","ell","ff","h","T","G","close","sn")
q0,q1,q2=[q for q,_ in qr]
assert len(q0)==2
nz(q0[1]);nz(1+ell[1])
def L(y):return dot(F6,[pe(p,y)for p in T])
def De(y):return pe(F6,y)*(pe(q1,y)-rho*pe(q0,y))
def Ag(y,j):return pe(es[j],y)
f0=nz(pe(F6,t));nz(De(t))
sg1=[];sg2=[]
for x in ff:
    y=x/eta
    z=L(y)
    f=nz(pe(F6,y))
    p=nz(pe(q0,y)-pe(q0,t))
    close(p-(y-t)*q0[1])
    d=(Ag(y,0)-pe(q0,t)*z)/(f*p)
    k=(z-d*f)/f0
    close(z-k*f0-d*f)
    close(Ag(y,0)-k*f0*pe(q0,t)-d*f*pe(q0,y))
    R1=k*De(t)+d*De(y)-Ag(y,1)+rho*Ag(y,0)
    R2=k*f0*pe(q2,t)+d*f*pe(q2,y)-Ag(y,2)
    # The full identity also controls the residual off the R1=0 surface.
    # R2-rho R1 = [d² De(y)+k(d+t-y)De(t)+(y-ell(0)-d) R1]/(1+ell').
    close((1+ell[1])*(R2-rho*R1)-d*d*De(y)-k*(d+t-y)*De(t)
            -(y-ell[0]-d)*R1)
    assert abs(R1)>B(".011")
    sg1.append(sn(R1));sg2.append(sn(R2))
assert sg1==[1,-1,-1,1,1] and sg2==[1,-1,-1,1,1]
print("Both actual tap pivots live on all five unused separated scalar clocks.")
print("First unpaid mixed mark and actual third mark signs at the unique scalar/G two-tap solve: + - - + +.")
print("Uniform strict first-unpaid magnitude > .011; no eighth on this fixed scalar attachment, regardless of old-anchor orientation.")
