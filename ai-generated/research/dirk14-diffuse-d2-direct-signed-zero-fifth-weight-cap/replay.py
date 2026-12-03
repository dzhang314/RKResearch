#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
import runpy
R=Path(__file__).resolve().parents[1]
D=R/"dirk14-diffuse-d2-direct-signed-double-echo-level"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="844ddeea0e3db36ba21c319a2a2134f80aa3f3c2a1c74bfad5ede32b0b8b31c6"
for l in M.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as cap:
    L=runpy.run_path(str(D/"replay.py"))
assert cap.getvalue()==(D/"expected.txt").read_text()
v=L["v"];K=v["K"];k=v["elt"];Y=v["Y"]
T=v["ys"][:6];G=v["gs"][:6];A=v["A"][:6]
from fractions import Fraction
assert all(t==k(Fraction(s)) for t,s in zip(T[:5],(0,1,"2/3","3/4","4/3")))
P=v["P"]; H=v["H"];S=v["S0"]; fit=v["fit"];ev=v["ev"]
card=fit(T,[K.one if j==4 else K.zero for j in range(6)])
assert card.degree()==5 and all(ev(card,t)==(K.one if j==4 else K.zero)for j,t in enumerate(T))
z=sum(a*ev(card,t)for a,t in zip(A[5],T))
assert z==A[5][4] and z!=0 and G[4]!=0
print("True fixed sixth scalar cardinal of the fifth donor is nonzero in the exact old field.")
L4=v["hull"](T[:4]);L5=v["hull"](T[:5])
r0=fit(T[:5],G[:5]);r1=fit(T[:5],[g*t for g,t in zip(G,T)][:5])
a4=k(r0.nth(4));assert a4
assert Y*r0-r1==L5.mul_ground(a4)
B0=H-P(r0);B1=S-P(r1);PL=P(L4);JL=L4.integrate()
L=Y-v["pol"](K.to_sympy(T[4]))
numA=PL*L.mul_ground(a4)-(B1-Y*B0)
numB=JL*L.mul_ground(a4)+r1.integrate()-Y*r0.integrate()
# g = -numB/numA on the regular no-fifth-tap chart.
cap=-numB
f=(cap-r0*numA)*(JL*numA+cap*PL)-L4*numA*(cap*B0-r0.integrate()*numA)
assert (numA.degree(),numB.degree(),f.degree())==(2,5,12)
assert numA.gcd(numB).degree()==0
c=k(f.LC());assert c and f==((Y*L5)**2).mul_ground(c)
print("At any separated sixth clock, the zero-fifth-tap scalar slope is regular or inconsistent.")
print("The original cleared second test is a nonzero constant times Y^2 times the actual five-donor hull squared.")
print("Scoped causal conclusion: zero fifth physical weight with a live sixth cannot retain the stipulated lower reads.")
