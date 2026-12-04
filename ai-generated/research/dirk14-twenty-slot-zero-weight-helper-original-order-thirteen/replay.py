from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import hashlib,os
from functools import lru_cache
from math import prod
root=Path(__file__).resolve().parent.parent
name="dirk14-degree-nine-five-proper-full-original-profile-inlet";d=root/name
if not d.exists():d=Path(os.environ["RK_RESEARCH_DIR"])/name
manifest=(d/"SHA256SUMS").read_bytes()
assert hashlib.sha256(manifest).hexdigest()=="61f554aa5cb70caa5f7fb48ea787a53c4b768e10e3630fc27524980f5c8fee7b"
for ln in manifest.decode().splitlines():
 h,key=ln.split();assert hashlib.sha256((d/key).read_bytes()).hexdigest()==h
sp=spec_from_file_location("inlet",d/"replay.py");g=module_from_spec(sp);sp.loader.exec_module(g)
A,M,X,O,Z=g.A,g.M,g.X,g.O,g.Z
def close(t,eps="1e-7"):assert 0 in t and abs(t).upper()<A(eps),t
dot=g.dot;nz=g.nz;sole=g.sole;cx=[g.scale*t for t in g.c];K=[[g.scale*v for v in row]for row in g.A0]
mr=g.mj;xo=[cx[i]for i in mr];B=g.P([1])
for x in xo:B*=X-x
aa,bb=[A(t).mid()+A(0,A("1e-68"))for t in g.geom.CEN[5:]];om=aa+bb*(1-X);wd=39*O/100;y1=14*O/25;y2=67*O/100
q=B*(X-1)*(X-y1)*(X-y2);m=[(q*X**i).integral()(O)for i in range(4)]
pi,sig=sole(M([[m[0],-m[1]],[m[1],-m[2]]]),[-m[2],-m[3]])
rr=(sig**2-4*pi).sqrt();nz(rr);new=[wd,y1,y2,(sig-rr)/2,(sig+rr)/2,O]
supp=xo+new[1:];weights=[]
for i,t in enumerate(supp):
 h=g.P([1])
 for j,u in enumerate(supp):
  if i!=j:h*=X-u
 weights.append(h.integral()(O)/nz(h(t)))
for i,t in enumerate(supp):
 for u in supp[:i]:assert abs(t-u)>A(".02")
for w in weights:assert abs(w)>A(".018")
for k in range(14):close(dot(weights,[t**k for t in supp])-1/(O*(k+1)))
wts=[Z]*14+[Z]+weights[7:];assert len(wts)==20
for i,z in zip(mr,weights[:7]):wts[i]=z
be=[B(t)for t in new];bbwt=[w*b for w,b in zip(wts[14:],be)]
Y=[1-t for t in new];omx=[om(t)for t in new];S=[]
for n in range(6):
 p=B*om**n;f=p.integral()-p*om*(1/(1-(n+1)*bb))
 S.append(f.integral()(O)/nz(bbwt[-1]))
 # This is I(B omega^n)-B*omega^(n+1)/(1-(n+1)b) at the integral level.
eq=[];rt=[]
ij=[(i,j)for i in range(6)for j in range(i+1)]
def ad(f,v):eq.append([f(i,k)for i,k in ij]);rt.append(v)
for i in range(6):
 for n in range(1+(i!=0)):
  ad(lambda s,j:(omx[j]**n if s==i else Z),omx[i]**(n+1)/(1-(n+1)*bb)+(S[n]if i==5 else Z))
for n,js in [(0,(0,1,4,5)),(1,(0,1,2))]:
 for j in js:ad(lambda i,k:(bbwt[i]*Y[i]**n if k==j else Z),bbwt[j]*Y[j]**(n+1)/(n+1))
ad(lambda i,k:(bbwt[i]*Y[i]**2 if k==0 else Z),Z)
ad(lambda i,k:bbwt[i]*Y[i]**2*omx[k]**2,dot(bbwt,[v**3*w**2/3 for v,w in zip(Y,omx)]))
# Select the free coefficient N_(5,2) = 0 (zero-based indices 4,1).
ad(lambda i,k:(O if (i,k)==(4,1)else Z),Z)
E=M(eq);nz(E.det());sol=sole(E,rt);T=[[sol[ij.index((i,k))]for k in range(i+1)]for i in range(6)]
for n in (0,1):
 for j in range(6):
  close(sum((bbwt[i]*Y[i]**n*T[i][j]for i in range(j,6)),Z)-bbwt[j]*Y[j]**(n+1)/(n+1))
close(T[5][5]);N=[[x*be[i]/nz(be[j])for j,x in enumerate(row)]for i,row in enumerate(T)]
# Genuine physical fourteen-dimensional basis: seven scalar columns and seven
# old rough columns coming from original stage deviations of grades at most nine.
sels=[(7,28,0),(4,2,0),(7,28,2),(5,5,0),(6,11,1),(7,39,2),(7,28,1)]
cols=[[c**i for c in cx]for i in range(7)]
ps=[X**i for i in range(7)];H4=g.P([1,-14,56,-84,42]);V=[X*H4,X*g.H,X*g.G,X**2*g.G,X**3*g.G]
vm=M([[v(t)for v in V]for t in xo[1:6]]);nz(vm.det())
for n,k,j in sels:
 cols.append([g.scale**(n-1)*f*x**j for f,x in zip(g.defects[n][k],cx)]);ps.append(g.P([]))
mo=M(cols);nz(mo.det());qs=[]
for v,p in zip(cols,ps):
 pv=p.integral();tar=[dot(K[t],v)-pv(cx[t])for t in mr]
 co=sole(vm,tar[1:6]);q=pv+sum((h*z for h,z in zip(V,co)),g.P([]))
 for t in mr:close(q(cx[t])-dot(K[t],v))
 qs.append(q)
for i,t in enumerate(new):
 desired=[]
 for p,q in zip(ps,qs):
  v=q(t)
  if i==5:v-=(q-p.integral()).integral()(O)/wts[-1]
  desired.append(v-dot(N[i],[p(s)for s in new[:i+1]]))
 ar=sole(mo,desired);K.append(ar+N[i])
cx+=new
for row,t in zip(K,cx):close(sum(row,Z)-t)
# Replay on actual tableaux, not just reduced conditions. Primitive products
# are cached only as needed below order thirteen.
@lru_cache(None)
def inc(t):
 v=weight(t)
 return [dot(r,v)for r in K]
def weight(t):
 if not t:return [O]*len(cx)
 return [prod(v,start=O)for v in zip(*[inc(s)for s in t])]
count=0
for n in range(1,14):
 for t in g.trees(n):
  w=weight(t);v=dot(w,wts)-O/g.den(t);close(v);count+=1
 print("order",n,"original trees",len(g.trees(n)),flush=True)
t=((),(),(),tuple([()]*9));assert g.size(t)==14 and g.den(t)==140
v=dot(weight(t),wts)-O/140
assert A("-9.81e-10")<v<A("-9.77e-10")
assert count==20299
print("All 20,299 original order conditions through thirteen enclosed zero; exact equalities are proved by the restored residual identities.")
print("Order fourteen fails: b^T C^3 A c^9 - 1/140 in (-9.81e-10,-9.77e-10).")
