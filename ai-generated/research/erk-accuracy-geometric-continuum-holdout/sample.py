"""Fixed direct-Butcher increment experiments; precise error-channel separation."""
from core import *
from models import *
from jets import wt,diffs,rho
import argparse,time
HIGH=320;QSET=(11,24,53)
def rep(T,bits):
 with G.context(precision=bits):
  A,b=T;z=G.mpfr(0);last=1+max(i for i,x in enumerate(b)if x)
  return tuple(tuple((j,G.mpfr(a))for j,a in enumerate(r)if a)for r in A[:last]),tuple((j,G.mpfr(v))for j,v in enumerate(b[:last])if v)
def valid(m,Y):
 n=m['id']
 if n=='spd-affine-geodesic':
  a,b,c=Y[:3];return a>0 and a*c>b*b
 if n=='lp-logarithmic-central-path':return min(Y[:3])>0 and Y[3]<min(COST) and Y[-1]>0
 if n=='smooth-shallow-water-primitive':return min(Y[:NS])>0
 if n=='stellar-vlasov-poisson-phase-grid':return min(Y)>=0
 return True
def run(m,T,P,y,h,bits,oracle=False):
 A,b=rep(T,bits);d=len(y)
 with G.context(precision=bits):
  F=G.mpfr;zero=F(0);x=tuple(F(v)for v in y);h=F(h)
  f=P.evaluator(F);exact=P.evaluator();bad=0;K=[]
  def cmb(r):
   z=[zero]*d
   for j,a in r:
    for i,w in enumerate(K[j]):z[i]=z[i]+a*w
   return tuple(h*v for v in z)
  for r in A:
   Y=x if not r else tuple(v+a for v,a in zip(x,cmb(r)));bad+=not bool(valid(m,Y))
   if oracle:
    z=exact(tuple(map(Q,Y)));K.append(tuple(F(v)for v in z))
   else:K.append(f(Y))
   if not all(G.is_finite(v)for v in K[-1]):raise ArithmeticError(('nonfinite',m['id'],bits,oracle))
  delta=cmb(b);out=tuple(a+b for a,b in zip(x,delta))
  if not all(G.is_finite(v)for v in delta+out):raise ArithmeticError(('nonfinite output',m['id'],bits,oracle))
 return delta,out,bad
def rmserr(x,y,m):
 w=wt(m)
 with G.context(precision=416):
  a=[G.mpfr(v)-G.mpfr(u)for v,u in zip(x,y)]
  return float(G.sqrt(sum(v*x*x for v,x in zip(w,a))/sum(w)))
def addq(a,b):return tuple(Q(x)+Q(y)for x,y in zip(a,b))
def exact_spd_R(s,h,T):
 W=mats(s['factor']);lam=list(map(Q,s['eigenvalues']));R=poly(T)
 def ev(x):
  ans=Q(0)
  for a in reversed(R):ans=ans*x+a
  return ans-1
 a=[ev(h*x)for x in lam];b=[x*y for x,y in zip(a,lam)]
 F=lambda q:matmul(matmul(W,diag(q)),trans(W))
 return sympack(F(a))+sympack(F(b))

def one(m,T,S,refs):
 P=Program(m);R={(z['state'],z['step']):z for z in refs['references']};O=[];F=[];checks=[];context=[]
 st=time.monotonic()
 for i,s in enumerate(m['states']):
  y=tuple(map(Q,s['y']));ys={}
  c0={}
  for q in QSET:
   with G.context(precision=q):z=tuple(Q(G.mpfr(v))for v in y)
   ys[q]=z;E,der=diffs(P,z);v,u=rho(P,der,z,m);c0[str(q)]={'rho':float(v),'slopeRMS':u}
  context.append(c0)
  for j,h in enumerate(map(Q,m['steps'])):
   ref=R[i,j];delta0=[Q(a)-b for a,b in zip(map(Q,ref['endpoint']),y)];floor=float(Q(ref['radiusUpper']))
   for k,t0 in T.items():
    t=load(t0)
    try:
     b,x,bad=run(m,t,P,y,h,HIGH);tr=rmserr(b,delta0,m)
     assert tr>1e3*floor,(m['id'],k,i,j,tr,floor)
     if i==0 and j in (0,2):
      b2,x2,bad2=run(m,t,P,y,h,384);dr=rmserr(b,b2,m)
      assert bad==bad2 and dr<1e-75*(1+rmserr(b,tuple(Q(0)for _ in y),m)),(m['id'],k,j,dr)
      if m['id']=='spd-affine-geodesic':
       ex=exact_spd_R(s,h,t);e=rmserr(b,ex,m);assert e<1e-75;checks.append({'method':k,'step':j,'exactRDifference':e,'highPrecisionDifference':dr})
      else:checks.append({'method':k,'step':j,'highPrecisionDifference':dr})
    except (ArithmeticError,ZeroDivisionError)as e:
     F.append({'state':i,'step':j,'method':k,'phase':'intended','reason':str(e)});continue
    V={'state':i,'step':j,'method':k,'truncation':tr,'truthRadius':floor,'intendedInvalidStages':int(bad),'format':{}}
    for q in QSET:
     try:
      t1=roundT(t,q);yq=ys[q]
      c,_,bc=run(m,t1,P,y,h,HIGH);d,_,bd=run(m,t1,P,yq,h,HIGH)
      r,u,br=run(m,t1,P,yq,h,q);o,v,bo=run(m,t1,P,yq,h,q,oracle=True)
      den=2.**(-q)*float(h)*c0[str(q)]['slopeRMS'];assert den>0
      a=rmserr(r,d,m);ao=rmserr(o,d,m)
      V['format'][str(q)]={'coefficient':rmserr(c,b,m),'input':rmserr(d,c,m),'arithmetic':a,
        'oracleArithmetic':ao,'arithmeticNormalized':a/den,'oracleNormalized':ao/den,
        'totalIncrement':rmserr(r,delta0,m),'oracleTotalIncrement':rmserr(o,delta0,m),
        'storedArithmetic':rmserr(u,addq(yq,d),m),'storedTotal':rmserr(u,list(map(Q,ref['endpoint'])),m),
        'bad':[int(bc),int(bd),int(br),int(bo)]}
     except (ArithmeticError,ZeroDivisionError)as e:
      F.append({'state':i,'step':j,'method':k,'phase':str(q),'reason':str(e)})
    O.append(V)
  print(m['id'],i,'records',len(O),'phase failures',len(F),'seconds',round(time.monotonic()-st,1),flush=True)
 return {'id':m['id'],'observations':O,'failures':F,'checks':checks,'contexts':context}
def main():
 a=argparse.ArgumentParser();a.add_argument('--model',type=int);q=a.parse_args()
 T=gzread(BASE/'tableaux.json.gz');S=gzread(BASE/'scores.json.gz');R={r['id']:r for r in gzread(BASE/'references.json.gz')};Z=[]
 for m in models():
  if q.model is not None and m['index']!=q.model:continue
  p=BASE/f'observations-{m["index"]}.json.gz';z=one(m,T,S,R[m['id']]);gzwrite(p,z);Z.append(z)
 if q.model is None:gzwrite(BASE/'observations.json.gz',Z)
if __name__=='__main__':main()
