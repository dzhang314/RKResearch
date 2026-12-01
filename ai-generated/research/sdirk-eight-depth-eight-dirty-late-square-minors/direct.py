"""Separate nonconfluent numerical controls: literal moments, individual weighted defects and Lagrange polynomials."""
from certify import D,build,det
from importlib.machinery import SourceFileLoader
from fractions import Fraction
from math import prod
from flint import fq_default_ctx as FF,fmpz_mod_poly_ctx as MP
import json,sys
C=D.parent;lit=SourceFileLoader('sevenLateLiteral',str(C/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module()
def enc(z):return list(map(int,z.to_list()))
def interp(P,ts,xs):
 T=P.gen();out=P.zero()
 for k,y in enumerate(ts):
  b=prod((T-t for i,t in enumerate(ts)if i!=k),start=P.one());out+=b*xs[k]/b(y)
 return out
def weights(P,ts,mu):
 T=P.gen();w=[]
 for k,y in enumerate(ts):
  b=prod((T-t for i,t in enumerate(ts)if i!=k),start=P.one());w.append(sum(int(1)*c*mu[j]for j,c in enumerate(b))/b(y))
 return w
def run():
 pts,_=build();p=1009;mass=json.loads((C/'sdirk-eight-depth-eight-long-prefix-mass-calibration/controls.json').read_text());jobs=[]
 for ik,sec in enumerate(json.loads((C/'sdirk-eight-depth-eight-all-finite-diagonals/control.json').read_text())['D42']):
  f=sec['v'];K=FF(p,1)if len(f)==2 else FF(modulus=MP(p)(f),var='v');v=K(-f[0]*pow(f[1],-1,p)%p)if len(f)==2 else K.gen();g=K(3);P,Cc,Tc,X=lit.pegs(K,v,g,False);x=-X[0]/X[1];t=P.gen()
  cut=lit.cuts(g,lit.front(g,v),5);cc=[(K(0),K(1)),(K(0),K(1)),(2-g*(2+3*x),K(2)),(1-g*(1+x),K(1))]
  for i,j in ((0,2),(1,3)):
   lo=lit.marked(cut,cc,[i],[j]);cc[i]=(K(1),K(0));cc[i]=(-lo,lit.marked(cut,cc,[i],[j]))
  q=cc[0][1]/g;rs=[a/b for a,b in cc[:2]];cs=[g,g*(1+v),g*(1+2*v),*rs,1-g*(1+3*x/2),1-g*(1+x)];eta=1+2*v-v*v;ka=4*v-eta*(2-v)
  fpol=(ka*(g*g+2*g*(t-g)-(t-g)**2)+2*(3*v-2)*(t-g)*(t-g*(1+v)));ps=[[u**i for i in range(n+1)]for u,n in zip([g,v,x],(112,61,16))]
  for j in (6,7):
   mp,mf,_,rho,_=mass[2*ik+(j-6)];assert mp==p and mf==f
   read=lambda a:K(a[0]if len(f)==2 and a else (0 if len(f)==2 else a));z=cs[:j];zz=[q*y for y in z];nx=9-j;mm=[lit.rd(g,'C'*k+'N'*nx)for k in range(j-1)]+[read(rho)/(q*q)]
   w=weights(P,z,mm);assert all(not a.is_zero()for a in w);early=[fpol(y)for y in z[:3]]
   # Solve the three or four late weighted defects from all paid zero moments; no quotient-ring square is reused.
   late=z[3:];ln=len(late);e=weights(P,late,[-sum(w[k]*early[k]*z[k]**h for k in range(3))for h in range(ln)]);d0=[*early,*[u/a for u,a in zip(e,w[3:])]]
   assert all(sum(a*b*c**h for a,b,c in zip(w,d0,z)).is_zero()for h in range(ln))
   u=[d0[i]-fpol(z[i])for i in range(j)];L=prod((t-y for y in zz[3:]),start=P.one());k3=prod((t-y for y in zz[:3]),start=P.one());H=L*k3
   av=[w[i]*H.derivative()(zz[i])for i in range(3,j)];ev=[w[i]*u[i]*L.derivative()(zz[i])for i in range(3,j)];sv=[w[i]*u[i]*u[i]*L.derivative()(zz[i])for i in range(3,j)]
   assert all(av[i]*sv[i]==k3(y)*ev[i]**2 for i,y in enumerate(zz[3:]));raws=[sum(a*b*b*c**n for a,b,c in zip(w,d0,zz))for n in range(1+(j==7))];assert all(not t.is_zero()for t in raws)
   b0=sum(a*fpol(y)**2 for a,y in zip(w,z));top=b0*t**(ln-1)
   if ln==4:top+=(sum(a*c*fpol(y)**2 for a,y,c in zip(w,z,zz))+L[ln-1]*b0)*t**(ln-2)
   c0=interp(P,zz[3:],av);c1=interp(P,zz[3:],[z0*a for z0,a in zip(zz[3:],av)]);c2=interp(P,zz[3:],[k3(z0)*b*b-a*top(z0)for z0,a,b in zip(zz[3:],av,ev)])
   for js,ix,ns,big,scale,_ in pts:
    if js!=j:continue
    dg=det([[h[k]for h in(c0,c1,c2)]for k in ix]);ff=sum((int(y)*ps[0][i]*ps[1][b]*ps[2][a]for (i,b,a),y in big.to_dict().items()),K(0))
    k=q**sum(ns)*scale.numerator/scale.denominator;assert dg==ff*k;assert not ff.is_zero();jobs.append([p,f,enc(k),enc(ff),enc(dg)])
  print('reference factor',len(f)-1,'six- and seven-site original weighted defect solves, all five literal determinant values and square residuals match',flush=True)
 return jobs
if __name__=='__main__':
 s=json.dumps(run(),separators=(',',':'))+'\n'
 if '--emit'in sys.argv:(D/'controls.json').write_text(s)
 else:assert(D/'controls.json').read_text()==s
