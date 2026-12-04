from pathlib import Path
import sys,importlib.util,io,contextlib
import os,hashlib
root=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent));prev=root/'dirk14-repeated-measured-fifteen-rank-and-terminal-sextic'
assert hashlib.sha256((prev/'SHA256SUMS').read_bytes()).hexdigest()=='85d8d0cd6b097629b898dd7ebccc7f1dc108ae5c32f3ad1d262798f7dda50976'
for line in (prev/'SHA256SUMS').read_text().splitlines():
 h,f=line.split();assert hashlib.sha256((prev/f).read_bytes()).hexdigest()==h
z=prev/'replay.py'
ss=importlib.util.spec_from_file_location('fixedexample',z);k=importlib.util.module_from_spec(ss)
with contextlib.redirect_stdout(io.StringIO()):ss.loader.exec_module(k)
from flint import arb as A,arb_poly as P,arb_mat as M,ctx
from math import prod
X,O,Z,nz,rt,ipt,sole,lz=k.X,k.O,k.Z,k.nz,k.rt,k.ipt,k.sole,k.lz
s,n=lz[3],lz[1];zi=[lz[j]for j in (0,2,4,5)];p=prod((X-z for z in zi),start=P([O]));p0=p(1-X)
# Measured m is the repeated initial zero here; both output weights nonzero.
def syst(al,d):
 mu=[O];md=[Z];ss=Z
 for j in range(1,6):ss+=O/nz(al+j);mu.append(mu[-1]*j/(al+j));md.append(-ss*mu[-1])
 rho=d-1
 V=240*rho**4-240*al*rho**3+(96*al**2+24*al)*rho**2+(-16*al**3+16*al)*rho+al**4-al**2
 da=-240*rho**3+(192*al+24)*rho**2+(-48*al**2+16)*rho+4*al**3-2*al;dd=960*rho**3-720*al*rho**2+2*(96*al**2+24*al)*rho-16*al**3+16*al
 return [sum((p0[j]*d**j*mu[j+1] for j in range(5)),Z),V],M([[sum((p0[j]*d**j*md[j+1]for j in range(5)),Z),sum((p0[j]*j*d**(j-1)*mu[j+1]for j in range(1,5)),Z)],[da,dd]])
c=[A('.9503646349217506'),A('1.022731517123146')]
for _ in range(9):
 e,j=syst(*c);delx=sole(j,e);c=[(x-y).mid()for x,y in zip(c,delx)]
e,j=syst(*c);ij=M([[x.mid()for x in rr]for rr in j.tolist()]).inv();rad=A('1e-170');bx=[x+A(0,rad)for x in c];norm=M([[1,0],[0,1]])-ij*syst(*bx)[1];lip=max(sum(abs(x).upper()for x in row)for row in norm.tolist());dis=max(abs(x).upper()for x in ij*M([[q]for q in e]));assert dis+lip*rad<rad;theta,d=bx;v=1/d
mu=[O]
for j in range(1,6):mu.append(mu[-1]*j/(j+theta))
u=(5-A(5).sqrt())/10;s3=[(1-u)*s,u*s,s];gs=[(1+A(5).sqrt())/1800*s**4,(1-A(5).sqrt())/1800*s**4,-s**4/180];q0,q1,et=sole(M([[f,f*c,p(c)]for f,c in zip(gs,s3)]),[c*p(c)for c in s3]);Q=P([q0,q1]);pb=p(1-d*X);qb=Q(1-d*X);K=P([sum((pb[k]*mu[k-j]for k in range(j+1,5)),Z)for j in range(4)]);zb=[(1-z)/d for z in zi];h3=ipt(zb,[-z*qb(z)/nz((z-1)*K(z))for z in zb]);hs=[rt(h3,z)for z in ('.25752164','.51275947','.75218975')]+[O];x=[Z]+hs+[v];g=[Z]+[pb(t)/nz(qb(t))for t in hs]+[Z]
sc=[X**i for i in range(4)]+[P([]),X**4,P([])];mk=[P([])]*4+[P([O]),P([]),X];V=[[a(t)+gg*l(t)for t,gg in zip(x,g)]for a,l in zip(sc,mk)]
ga=hs[0]**3/(6*g[1]);adj=[P([]),P([]),P([ga])]
def targets():return [[p.integral()(t)+f*v(t)for t,f in zip(x,g)]for p,v in zip(sc,adj)]
def entry(j):
 tg=targets();return sole(M([r[:j]for r in V[:j]]),[r[j-1]for r in tg[:j]])
def dot(a,b):return sum((u*v for u,v in zip(a,b)),Z)
cols=[entry(j)for j in range(1,4)]
def err(j):
 return ipt(hs[:len(cols)-1],[(dot(r,V[j])-sc[j].integral()(x[i]))/g[i]for i,r in enumerate(cols)if i])
for j in (3,4):adj.append(err(j))
cols.append(entry(4))
for j in (5,6):adj.append(err(j))
cols+= [entry(5),entry(6)]
def zero(z): assert 0 in z and abs(z)<A('1e-80'),z
for i,r in enumerate(cols):
 for q,b in zip(V,targets()):zero(dot(r,q)-b[i])
# Exact known clean column; one new adjoint is chosen to annihilate its scalar/marked mismatch.
df=dot(cols[-1],[t**5 for t in x])-v**6/6;dl=dot(cols[-1],[f*t*t for f,t in zip(g,x)]);nz(df);nz(dl)
r5=dl;r2=-df
sc.append(X**5*r5);mk.append(X**2*r2);V.append([sc[-1](t)+gg*mk[-1](t)for t,gg in zip(x,g)])
poly8=ipt(hs,[(dot(r,V[-1])-sc[-1].integral()(x[i]))/g[i]for i,r in enumerate(cols[1:5],1)]);adj.append(poly8)
for i,r in enumerate(cols):zero(dot(r,V[-1])-targets()[-1][i])
# Null tests on the six known output sites; one may not treat this as seven known columns.
ind=[0,1,2,3,4,5];HM=M([V[j]for j in ind]);ke=[sole(HM.transpose(),[-a for a in V[j]])+[O if i==j else Z for i in (6,7)]for j in (6,7)]
H4=prod((X-t for t in hs),start=P([O]));F=[];G=[]
for a in ke:
 pk=sum((u*z for u,z in zip(sc,a)),P([]));pl=sum((u*z for u,z in zip(mk,a)),P([]));pe=sum((u*z for u,z in zip(adj,a)),P([]))
 v0,rr=divmod(qb*pk+pb*pl,H4);[zero(q)for q in rr.coeffs()];v1,rr=divmod(qb*pk.integral()+pb*pe,H4);[zero(q)for q in rr.coeffs()];F.append(v0);G.append(v1)
gate=F[0]*G[1]-F[1]*G[0]
