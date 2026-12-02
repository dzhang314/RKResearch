"""Independently recompute the specific algebraic forward root, then exact resultant guards."""
import os,sys,runpy
from hashlib import sha256
from pathlib import Path
repo=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
name='erk12-f8-separated-endpoint-cubic-origin-exterior-eleven'
local=Path(__file__).resolve().parent.parent/name
d=Path(os.environ.get('RK_EXTERIOR_ELEVEN_DIR',str(repo/name if (repo/name).exists() else local)))
manifest=d/'MANIFEST.sha256'
assert sha256(manifest.read_bytes()).hexdigest()=="08f966cd69d3cc8dcc4aa3c7d77f732ef4e4a6b2dfafa18f6d9f80e45c0a9a53"
for ln in manifest.read_text().splitlines():
    h,p=ln.split(maxsplit=1)
    assert sha256((d/p).read_bytes()).hexdigest()==h
sys.path.insert(0,str(d))
B=runpy.run_path(str(d/'bound.py'))
K=B['contract']()
Q,o,z=B['Q'],B['o'],B['z'];ev,nodal=B['ev'],B['nodal'];guard=B['guard']
x,y=K['x'],K['y']
xs=[x,y,o]
m=[o,y**3*(6*y*y-15*x*y+10*x*x)/x**5,
    (30*x*x*y-20*x*x-60*x*y+45*x+30*y-24)/x**5]
w=[o/(v*ev(nodal(xs[:i]+xs[i+1:],Q),a,z))for i,(v,a)in enumerate(zip(m,xs))]
J=list(map(Q,[-1,20,-120,300,-330,132]))
Xi=sum((q*v*ev(J,o-v,z)for q,v in zip(w,xs)),z);guard(Xi)
P=[]
for j in (1,2):
    h=[z]*j+nodal(xs,Q)
    pi=[v/(i+1)for i,v in enumerate(h)] # coefficients of I_r h / r
    lam=sum((c*t*ev(pi,t,z)for c,t in zip(w,xs)),z)
    H=[-lam*v-Xi*k for v,k in zip(J,pi+[z]*(6-len(pi)))]
    guard(H[-1]);P.append(H)
S=[[z]*i+p+[z]*(4-i)for p in P for i in range(5)]
res=o
for i in range(10):
    j=max(range(i,10),key=lambda j:float(abs(S[j][i])))
    if j!=i:S[i],S[j]=S[j],S[i];res=-res
    a=S[i][i];guard(a);res*=a
    for j in range(i+1,10):
        q=S[j][i]/a
        S[j]=[k-q*u for k,u in zip(S[j],S[i])]
guard(res)
print("True undivided terminal probes, quotient degree (5,5), resultant",res.str(24))
r=o-K['a']
w=[r*ev(p,r,z)for p in P]
for t in w:guard(t)
print("Both actual literal terminal probes at the certified last scalar",*[t.str(20)for t in w])
