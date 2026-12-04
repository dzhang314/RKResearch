from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'dirk14-seven-row-four-rough-forward-inlet-rigidity'))
from sevenexact import *
import sevenexact as ax
from sevengatesfinal import ga,gb,g0,f1,get_formulas
from fractions import Fraction
from flint import fmpq as Q,fmpq_mat as QM
from itertools import combinations
def nn(s):
 q=Fraction(str(s));return A(Q(q.numerator,q.denominator))
def co(q,inds):return [(int(k[inds[0]]),int(k[inds[1]]),nn(v))for k,v in q.to_dict().items()]
FF=[(co(v.n,[1,3]),co(v.d,[1,3]))for v in(ga*f1,gb,g0/f1)]
models=[([(int(i),int(j),nn(t))for i,j,t in a],[(int(i),int(j),nn(t))for i,j,t in b])for a,b in get_formulas()]
def jac(n):
 mu=lambda j:Q(1,(j+2)*(j+3));m=QM([[mu(j+i)for j in range(n)]for i in range(n)]);v=m.solve(QM([[-mu(n+i)]for i in range(n)])).entries();return list(map(A,v+[Q(1)]))
jj=[jac(n)for n in (5,6,7)]
def value(p,x):
 y=D(Z)
 for a in p[::-1]:y=y*x+a
 return y
def add(p,q,k):
 return [(p[i]if i<len(p)else D(Z))+(q[i]*k if i<len(q)else D(Z))for i in range(max(len(p),len(q)))]
def divlin(p,s):
 v=D(Z);out=[]
 for c in p[:0:-1]:v=v*s+c;out.append(v)
 return out[::-1]
def prim(p):return [D(Z)]+[q/(j+1)for j,q in enumerate(p)]
def rr(ft,x,z):
 def fun(cs):return sum((x**i*z**j*t for i,j,t in cs),D(Z))
 return fun(ft[0])/fun(ft[1])
def rig(v,keep=False):
 x,e,z,s,n,m,w=v;J=[[value(p,t)for p in jj]for t in(s,n)];b,a=lin([row[:2]for row in J],[-row[2]for row in J]);H=add(add(list(map(D,jj[2])),list(map(D,jj[1])),a),list(map(D,jj[0])),b)
 Jm=divlin(divlin(H,s),n);r0=value(Jm,m);P=divlin(Jm,m);q=[t*s**j for j,t in enumerate(P)];k=value(q,1/e);q=[z/k for z in q];y,fx,fy=[rr(models[i],x,e)for i in(0,2,3)];ts=[1/e,x/e,y/e,z/e,w];F=[value(q,t)for t in ts];A0,B0,C0=[rr(f,x,z)for f in FF];U3=(A0*F[3]+B0)*F[3]+C0
 G=hull(ts);jQ=prim(q);XQ=prim([D(Z)]+q);end=value(XQ,D(O))/value(q,D(O));aaa=(value(jQ,D(O))-value(XQ,D(O)))/q[0];U4=value(prim(G),D(O))-end*value(G,D(O))-aaa*G[0]
 V=prim(add(G,q,-G[0]/q[0]));lam=[]
 from math import prod
 for j,t in enumerate(ts):lam.append(1/prod((t-u for i,u in enumerate(ts)if i!=j),start=D(O)))
 def heaps(p):
  y=[l*value(p,t)/fd for l,t,fd in zip(lam,ts,F)];return sum(y,D(Z)),sum((v*t for v,t in zip(y,ts)),D(Z))
 l1,r1=heaps(XQ);l2,r2=heaps(V);D0=r1*l2-r2*l1
 G4=hull(ts[:4]);da=prim(add([v*q[0]for v in G4],q,-G4[0]));i0=value(da,ts[0])/F[0];i1=value(da,ts[1])/F[1];ell=i0+(i1-i0)*(w-ts[0])/(ts[1]-ts[0]);wgate=(value(da,w)-value(q,w)*ell)/value(G4,w)
 out=[r0,F[1]-fx,F[2]-fy,U3,U4,wgate]
 if keep:return out,ts,F,q,k,P,G,(l1,r1,l2,r2),end,aaa
 return out
def jacob(v,fix,rod=False):
 ix=[j for j in range(7)if j!=fix];ax.WIDTH=len(ix)
 ud=[D(a,[O if i==j else Z for i in ix])if j!=fix else D(a)for j,a in enumerate(v)];ff=rig(ud);return M([[q.v]for q in ff]),M([q.d for q in ff])
def proof(sds,fix=3,debug=False):
 u=[nn(s)for s in sds];ix=[i for i in range(7)if i!=fix]
 for k in range(9):
  f,J=jacob(u,fix);h=J.solve(f).entries()
  if debug:print(k,'step',max(abs(float(d))for d in h),'res',max(abs(float(d))for d in f.entries()),'det',float(J.det()),flush=True)
  for i,d in zip(ix,h):u[i]=(u[i]-d).mid()
 f,J=jacob(u,fix);I=M([[q.mid()for q in row]for row in J.tolist()]).inv();rad=A('1e-145');box=[z+A(0,rad)if i in ix else z for i,z in enumerate(u)];fb,Jb=jacob(box,fix);B=M([[int(i==j)for j in range(6)]for i in range(6)])-I*Jb;lip=max(sum(abs(z).upper()for z in row)for row in B.tolist());off=max(abs(z).upper()for z in (I*f).entries());assert off+lip*rad<rad,([float(off),float(lip)])
 ax.WIDTH=1;ft=rig([D(a,[O if i==fix else Z])for i,a in enumerate(box)]);du=(-Jb.solve(M([f.d for f in ft]))).entries();der=[du[ix.index(i)]if i!=fix else O for i in range(7)];return box,(off,lip,Jb.det()),der
sds=['.3738411309843','1.5244312520995','1.4872038807927','1.6951465926259','.075886403503048','.24082764687194','.400618371878']
if __name__=='__main__':
 u,cert,der=proof(sds,debug=True);print('shape',*[t.str(12)for t in u]);print('cert',*[t.str(8)for t in cert]);print('tangent d/ds',*[t.str(8)for t in der])
