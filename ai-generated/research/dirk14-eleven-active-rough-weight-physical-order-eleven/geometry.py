from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import hashlib,types,os
from flint import arb as A,arb_poly as P,arb_mat as M,ctx
base=Path(__file__).resolve().parent.parent
def pin(name,digest):
 d=base/name
 if not d.exists():d=Path(os.environ["RK_RESEARCH_DIR"])/name
 manifest=(d/"SHA256SUMS").read_bytes();assert hashlib.sha256(manifest).hexdigest()==digest
 for line in manifest.decode().splitlines():
  h,k=line.split();assert hashlib.sha256((d/k).read_bytes()).hexdigest()==h
 return d/"replay.py"
fp=pin("dirk14-degree-nine-five-proper-full-original-profile-inlet","61f554aa5cb70caa5f7fb48ea787a53c4b768e10e3630fc27524980f5c8fee7b")
fg=pin("dirk14-degree-nine-five-proper-affine-moment-geometry","cf8b70a4d6d0fb3988988f849dc28515bb975927e406b38dbc23207d28041597")
sp=spec_from_file_location("geomsharp",fg);gs=module_from_spec(sp);sp.loader.exec_module(gs);ctx.prec=1300
Z=A(0);O=A(1);X=P([0,1]);hcen=[A(t).mid()for t in gs.CEN]
for k in range(3):
 f,df=gs.vals(hcen);hcen=[(x-r[0]).mid()for x,r in zip(hcen,(df.inv()*f).tolist())]
rad=A("1e-176");box=[x+A(0,rad)for x in hcen]
f,df=gs.vals(hcen);_,di=gs.vals(box);iv=df.inv()
err=M([[int(i==j)for j in range(7)]for i in range(7)])-iv*di
l=max(sum((abs(x).upper()for x in row),Z)for row in err.tolist());eta=max(abs(x[0]).upper()for x in (iv*f).tolist())
assert eta+l*rad<rad and max(abs(y-A(t)).upper()for y,t in zip(box,gs.CEN))<A("1e-68")
sharp=box[:5]+[1+box[5]/box[6]]
txt=fp.read_text().split("@lru_cache(None)\ndef trees(n)")[0]
checked=lambda old,new:txt.replace(old,new)if txt.count(old)==1 else 1/0
txt=checked("clocks=geom.run();ctx.prec=900","clocks=sharp;ctx.prec=1300")
txt=checked('".00606",165','".00606",475')
txt=checked("'.456',123","'.456',409")
g=types.ModuleType("core");g.__file__=str(fp);g.sharp=sharp;exec(compile(txt,str(fp),"exec"),g.__dict__)
assert abs(g.rthird).rad()<A("1e-123") and abs(g.k).rad()<A("1e-145")
dot,nz,sole,iso=g.dot,g.nz,g.sole,g.iso
I=lambda q:q.integral()(O)
c0=[g.scale*t for t in g.c[:9]];s=c0[5]
Ao=[[g.scale*t for t in row] for row in g.A0[:9]]
f0=[g.scale**4*t for t in g.apply(g.h)[:9]]
ids=[2,4,6,7,8];xr=[c0[k]for k in ids]
def hull(l):
 w=P([O])
 for t in l:w*=X-t
 return w
def near(p,a,eps,q=210):return iso(p,str(a-eps),str(a+eps),q)
def vand(x,k):return M([[t**i for i in range(k)]for t in x])
R=hull(xr);pr=P(sole(vand(xr,5),[f0[k]for k in ids]));pm=pr*(1/nz(pr[4]))
rts=[near(pm,t,.0001,278)for t in (.067260,.427692,.680861,.938280)]
W=X*(X-s)*pr;mu=[I(W*X**j)for j in range(8)]
# Mixed-mode inputs vanish on all nine old rows. Their traces on future
# measured sites are P, and on future rough sites are P+pQ.
ps=[X*R,-s*pr(Z)/nz(R(Z))*R-pr*(X-s),-pr*X*(X-s)]
qs=[P([]),X-s,X*(X-s)]
def cross(a,b):return [a[(k+1)%3]*b[(k+2)%3]-a[(k+2)%3]*b[(k+1)%3]for k in range(3)]
def geom(y,z):
 m=[mu[i+2]-(y+z)*mu[i+1]+y*z*mu[i]for i in range(6)]
 Q=P(sole(M([m[i:i+3]for i in range(3)]),[-v for v in m[3:]])+[O])
 Bf=hull([Z,s,y,z]);B=Bf*Q
 vals=[]
 for r in rts:
  G=I(B*divmod(pr,X-r)[0]);vals.append(-Bf(r)/nz(G*R(r)))
 Us=Q*P(sole(vand(rts,4),vals))
 co=cross([p(y)for p in ps],[p(z)for p in ps]);input=sum((v*p for v,p in zip(co,ps)),P([]))
 return I(Us*input.integral()),Q,B,Us
y=A(".305");ys=iso(lambda t:geom(y,t)[0],".73338",".73340",210)
v,Q,B,U=geom(y,ys);assert 0 in v
mw=[y,ys]+[near(Q,t,.001,140)for t in (.211846,.796367,1.068357)]
mx=[Z,s]+mw
K=P([])
for r in rts:
 Li=divmod(pm,X-r)[0]*(1/nz(pm.derivative()(r)))
 H=I(B*divmod(pr,X-r)[0]);K+=Li*(-B(r)/nz(H*R(r)))
K-=pr*(K(O)/nz(pr(O)))
alpha=A('3e-10');N=pm*(X-1)*(X-A('.55'))+alpha*K
nc=(.126365,.399104,.571684,.640179,.926761)
nr=[near(N,t,.00001,122)for t in nc]+[O]
assert 0 in N(O)
for i,t in enumerate(nr):
 for q in c0+mw+nr[:i]:nz(t-q)
xall=xr+nr;H=hull(xall)
rw=[alpha/nz(pr(t)*g.prod((t-z for j,z in enumerate(xall)if j!=i),start=O))for i,t in enumerate(xall)]
mwgt=[I(pr*divmod(B,X-t)[0])/nz(pr(t)*g.prod((t-z for j,z in enumerate(mx)if j!=i),start=O))for i,t in enumerate(mx)]
c=c0+mw+nr
w=[mwgt[0],Z,rw[0],Z,rw[1],mwgt[1],rw[2],rw[3],rw[4]]+mwgt[2:]+rw[5:]
f=f0+[Z]*5+[pr(x)for x in nr];h=[g.scale**3*t for t in g.h[:9]]+[Z]*11
for k in range(14):
 assert 0 in dot(w,[x**k for x in c])-O/(k+1)
for t in w:
 if t!=Z:nz(t)
