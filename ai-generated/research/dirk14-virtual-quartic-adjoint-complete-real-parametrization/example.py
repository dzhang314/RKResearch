from pathlib import Path
import sys,hashlib
d=Path(__file__).resolve().parents[1]/'dirk14-virtual-quartic-cut-real-order-twelve'
assert hashlib.sha256((d/'SHA256SUMS').read_bytes()).hexdigest()=='50c1b4b58005cbc586c0febfb2f430272fa10040f5b1c3d0dea00d1fa4dfd968'
for line in (d/'SHA256SUMS').read_text().splitlines():
    dg,f=line.split();assert hashlib.sha256((d/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(d))
from geo13 import *
from math import comb
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):box,jd,g=verified()
x=g['vs'];z=[O-t for t in x];p0=g['p'];p1=g['pi'];w=[pp(p1,t) for t in x];jw=[pp(g['jpi'],t)for t in x]
v,b=solve([[O,z[i]]for i in(0,3)],[jw[i]/nz(w[i])for i in(0,3)])
def comp(f,a,d):
    out=[]
    for c in reversed(f):out=add(mul(out,[a,d]),[c])
    return out
pi=comp(p1,O,-O);check([pi[0]],'1e-110')
T=3*(O/2-b)*pi[1]/nz(pi[2]);k=v/nz(T);R=[O]
for j in range(1,4):R.append((4-j)*(O/(j+1)-b)*R[-1]/j)
p=[-k]+[(j*O/(4-j)-k)*R[j]for j in range(1,4)]+[(O/5-b)*R[3]]
q=comp(p0,O,-T);nz(k);nz(T);nz(p[4]);[nz(t)for t in R];C=q[4]/p[4];check([a-C*c for a,c in zip(q,p)],'1e-91')
L=-k-O/3;U=[L*k,(k+O)/6+L*b];[nz(pp(U,zz/T)*pp(R,zz/T)*zz/T)for zz in z];check([pp(p,zz/T)for zz in z],'1e-84')
print('recovered b,k,T',*[t.str(12)for t in (b,k,T)],'leading coefficient',p[4].str(10))
print('all four virtual roots survive scaling; quartic coefficients and nonzero virtual data checked')
