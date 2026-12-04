from pathlib import Path
import hashlib,sys
for old,pin in [('dirk14-moving-scalar-nine-adjoint-real-order-thirteen','77873c705f717f0b546c7592a845088a230c26407f678f6fc2de549abd131b0b'),('dirk14-nine-row-two-scalar-lobatto-inlet','ccf4cae2c5bc260c897f9da6fd0a33f2fe09a663dea0ef2643f4ba65adf18797')]:
 previous=Path(__file__).resolve().parents[1]/old;assert hashlib.sha256((previous/'SHA256SUMS').read_bytes()).hexdigest()==pin
 for line in (previous/'SHA256SUMS').read_text().splitlines():
  digest,name=line.split();assert hashlib.sha256((previous/name).read_bytes()).hexdigest()==digest
 sys.path.insert(0,str(previous))
from eightsuffix import *
from ninecert import checks,mondiv
import sevenexact as ax
from math import prod
a0=nn('.0030256114511502')
seeds='''0.06318769319542603 0.0643751500677757 0.2051338165902827 0.3996864166917475 0.4966902858727048 0.6005745001095694 0.7948860202970244 0.9356281989197436 .38805942363236423 .4408533146022951 1.8540077715103322 .15744350175788413 .2571861356877284 .9782519799131715 .5804226387923649 1.874300494612854 1.1825552248767932'''.split()
def det(rows):
 n=len(rows); A0=[r[:]for r in rows];sc=D(O)
 for j in range(n-1):
  i=max(range(j,n),key=lambda i:float(abs(A0[i][j].v)));assert 0 not in A0[i][j].v
  if i!=j:A0[i],A0[j]=A0[j],A0[i];sc=-sc
  q=A0[j][j];sc=sc*q
  for i in range(j+1,n):
   k=A0[i][j]/q
   for h in range(j+1,n):A0[i][h]=A0[i][h]-k*A0[j][h]
 return sc*A0[-1][-1]
def interp(xs,ys):return lin([[t**j for j in range(len(xs))]for t in xs],ys)
def model(a,u,more=False):
 b,*_=u;nodes=u[1:8];x,l,z,w,t6,th,d,q,e=u[8:];m,s,n=[nodes[i]for i in(2,4,6)];vs=[nodes[i]for i in(0,1,3,5)]
 H=add(add(list(map(D,jj[2])),list(map(D,jj[1])),a),list(map(D,jj[0])),b);out=[value(H,t)for t in nodes];pm=hull(vs);raw=[q*l**i for i,q in enumerate(pm)];t0=value(raw,D(O));T=[y/t0 for y in raw];y,fx,fy=[rr(models[i],x,D(Z))for i in(0,2,3)];ts=[D(O),x,y,z,w];F=[value(T,t)for t in ts];ga,gb,gc=[rr(p,x,z)for p in FF];f6=(ga*F[3]+gb)*F[3]+gc;G=hull(ts[:4]);J=prim(add([p*T[0]for p in G],T,-G[0]));j1=value(J,ts[0])/F[0];j2=value(J,ts[1])/F[1];L=j1+(j2-j1)*(w-ts[0])/(ts[1]-ts[0]);K=(value(J,w)-F[4]*L)/value(G,w)
 out.extend([F[1]-fx,F[2]-fy,f6,K]);g5=hull(ts);jxt=prim([D(Z)]+T);rit=interp(ts,[value(jxt,t)/ff for t,ff in zip(ts,F)]);eta=rit[3]/rit[4]-g5[4];V=interp(ts[:4],[(t-eta)*value(jxt,t)/ff for t,ff in zip(ts[:4],F[:4])]);out.append(((t6-eta)*value(jxt,t6)-value(T,t6)*value(V,t6))/value(g5,t6));zb=[(1-t)/d for t in vs];pb=hull(zb);v=(1-m)/d;mu=[D(O)]
 for j in range(1,6):mu.append(mu[-1]*j/(j+th))
 def adv(t,old):
  nu=[D(Z),-sum((pb[k]*sum((t**j*old[k-j]for j in range(k)),D(Z))for k in range(1,5)),D(Z))/value(pb,t)]
  for j in range(1,6):nu.append(t*nu[-1]+old[j])
  return nu
 M5=adv(q,mu);N=adv(e,M5);clean=lambda j:[v**j,N[j],M5[j],M5[j+1],v**(j+1)/(j+1)]
 def mat(j,h1,h2):return[e**(j-1)if h1 else N[j],M5[j],M5[j+1],e**j/(j+1)if h2 else N[j+1]/(j+1),M5[j+1]/(j+1)]
 rt=[mat(j,False,False)for j in range(1,6)];ci=max(combinations(range(5),4),key=lambda t:float(abs(M([[z.v for z in rt[i][:4]]for i in t]).det())));coeff=lin([rt[i][:4]for i in ci],[rt[i][-1]for i in ci]);r=e+coeff[-1]
 out.extend([dot(pb,mu[1:]),det([[M5[j],mu[j],mu[j+1],M5[j+1]/(j+1)]for j in range(1,5)]),det([clean(j)for j in range(1,6)]),det([mat(j,True,False)for j in range(1,6)])+det([mat(j,False,True)for j in range(1,6)])]);eb=eta*l;zeta=1-d*r;kr=[sum((pb[k]*mu[k-j]for k in range(j+1,5)),D(Z))for j in range(4)];old=[l*t for t in ts]+[l*t6];bg=hull(old);weights=[];om=[]
 for j,t in enumerate([D(Z),D(O),*nodes]):
  p=hull([u for i,u in enumerate([D(Z),D(O),*nodes])if i!=j]);weights.append(value(prim(p),D(O))/value(p,t))
 om=[weights[2+j]for j in(0,1,3,5)];pder=[(j+1)*p for j,p in enumerate(pm[1:])];support=sum(((t-eb)*(t-zeta)*value(kr,y)/(om0*value(pder,t)**2*value(bg,t)*y*(y-q)*(y-e)) for t,y,om0 in zip(vs,zb,om)),D(Z));out.append(support)
 if more:return locals()
 return out
def proof():
 u=list(map(nn,seeds));n=len(u);ax.WIDTH=n
 def fj(v):
  q=model(D(a0),[D(t,[O if j==i else Z for j in range(n)])for i,t in enumerate(v)]);return M([[z.v]for z in q]),M([z.d for z in q])
 for i in range(6):
  f,j=fj(u);h=j.solve(f).entries();u=[(q-y).mid()for q,y in zip(u,h)]
 f,j=fj(u);rad=A('1e-95');bx=[q+A(0,rad)for q in u];fb,jb=fj(bx);im=M([[v.mid()for v in row]for row in j.tolist()]).inv();E=M([[int(i==j)for i in range(n)]for j in range(n)])-im*jb;lip=max(sum(abs(t).upper()for t in row)for row in E.tolist());off=max(abs(t).upper()for t in(im*f).entries());assert off+lip*rad<rad
 ax.WIDTH=1;dr=model(D(a0,[O]),[D(v)for v in bx]);rhs=M([[ds(v)[0]]for v in dr]);slope=(-jb.solve(rhs)).entries();nz(slope[5]);nz(slope[7]);return bx,[off,lip,jb.det()],slope
if __name__=='__main__':
 u,cert,tg=proof();q=model(D(a0),list(map(D,u)),True);print('matched 17-variable contraction; radius 1e-95. center escape, contraction, determinant',*[t.str(8)for t in cert]);print('Jacobi a,b',a0.str(17),u[0].str(17),'measured s,n,m',*[q[k].v.str(13)for k in('s','n','m')]);print('d(b,s,n,m)/da',*[tg[i].str(11)for i in(0,5,7,3)]);print('sixth rough physical',q['old'][-1].v.str(14),'reverse pole',q['r'].v.str(12),'last compatibility',q['out'][-1].v.str(5))

