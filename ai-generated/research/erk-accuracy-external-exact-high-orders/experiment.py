"""Reuse prior frozen reference endpoints, adding new methods only."""
import sys,argparse,json,math,time
from pathlib import Path
from core import Q,G,gzread,gzwrite,sha,dump,poly
from algebra import load,roundT
from flint import ctx,arb,fmpq,arb_series
def cv(x):return arb(fmpq(str(Q(x))))
def ball_table(ring,T):
 basis=ring.arb_basis()
 return tuple(tuple(ring.evaluate(a,basis)for a in row)for row in T[0]),tuple(ring.evaluate(a,basis)for a in T[1])
def rational_ball_table(T):
 return tuple(tuple(cv(a)for a in row)for row in T[0]),tuple(cv(a)for a in T[1])
def vadd(x,y):return tuple(a+b for a,b in zip(x,y))
def vsub(x,y):return tuple(a-b for a,b in zip(x,y))
def scale(x,y):return tuple(a*y for a in x)
def lincomb(row,K,d):
 zero=tuple(arb(0)for _ in range(d));s=zero
 for a,v in zip(row,K):
  if not a.is_zero():s=vadd(s,scale(v,a))
 return s
def step_ball(P,A,b,y,h):
 f=P.evaluator(cv);K=[]
 for row in A:K.append(f(vadd(y,scale(lincomb(row,K,len(y)),h))))
 return scale(lincomb(b,K,len(y)),h)
def series_ball(P,A,b,y,N):
 """Formal truncated-series evaluation at the exact tableau coefficients."""
 ctx.cap=N+1
 f=P.evaluator(cv);x=tuple(arb_series([v],prec=N+1)for v in y);h=arb_series([0,1],prec=N+1);K=[]
 def cmb(row):
  u=[arb_series([],prec=N+1)for _ in y]
  for a,v in zip(row,K):
   if not a.is_zero():u=list(vadd(u,scale(v,a)))
  return scale(u,h)
 for row in A:K.append(f(vadd(x,cmb(row))))
 return cmb(b)
def nball(x,m,knownzero=False):
 w=wt(m);M=sum(w);mid=sum((v.mid()**2*a for a,v in zip(w,x)),arb(0))/M
 rad=sum((v.rad()**2*a for a,v in zip(w,x)),arb(0))/M
 a=mid.sqrt();b=rad.sqrt()
 center=float(a.mid());r=float(b.upper())+float(a.rad())
 assert math.isfinite(center+r)
 if knownzero:
  assert all(v.contains(0)for v in x)
  return 0.,r
 if center<=10*r:
  return None,r
 return center,r
def actual(m,P,x,y,h,t,tq,ref,ctxs):
 # t is certified binary320 intended representation; exact coefficient
 # output enclosure checked separately on each cell below.
 delta,out,bad=run(m,t,P,y,h,320)
 floor=float(Q(ref['radiusUpper']));truth=[Q(a)-b for a,b in zip(map(Q,ref['endpoint']),y)]
 tr=rmserr(delta,truth,m)
 assert tr>1e3*floor,(m['id'],tr,floor)
 z=dict(truncation=tr,truthRadius=floor,intendedInvalidStages=int(bad),format={})
 errors=[]
 for q in (11,24,53):
  try:
   yq=ctxs[q]['y'];t1=tq[q]
   c,_,bc=run(m,t1,P,y,h,320);d,_,bd=run(m,t1,P,yq,h,320)
   r,u,br=run(m,t1,P,yq,h,q);o,v,bo=run(m,t1,P,yq,h,q,oracle=True)
   den=2.**(-q)*float(h)*ctxs[q]['slopeRMS']
   assert den>0
   a,ao=rmserr(r,d,m),rmserr(o,d,m)
   z['format'][str(q)]={'coefficient':rmserr(c,delta,m),'input':rmserr(d,c,m),'arithmetic':a,'oracleArithmetic':ao,
       'arithmeticNormalized':a/den,'oracleNormalized':ao/den,'totalIncrement':rmserr(r,truth,m),'oracleTotalIncrement':rmserr(o,truth,m),
       'storedArithmetic':rmserr(u,tuple(Q(a)+Q(b)for a,b in zip(yq,d)),m),'storedTotal':rmserr(u,list(map(Q,ref['endpoint'])),m),
       'bad':[int(bc),int(bd),int(br),int(bo)]}
  except (ArithmeticError,ZeroDivisionError,ValueError)as e:errors.append({'phase':str(q),'reason':str(e)})
 return delta,z,errors
def method_predictions(m,P,y,H,TA,TQ,S,truth):
 p=S['order'];N=p+2
 # At exact algebraic coefficients, this recurrence equals signed B-series
 # contraction but never enumerates or differentiates all p+2 trees.
 v=series_ball(P,*TA,y,N)
 for n in range(1,p+1):
  assert all((w[n]-cv(x[n])).contains(0)for w,x in zip(v,truth)),(m['id'],p,n)
 a=vsub(tuple(w[p+1]for w in v),tuple(cv(x[p+1])for x in truth))
 b=vsub(tuple(w[p+2]for w in v),tuple(cv(x[p+2])for x in truth))
 spd=m['id']=='spd-affine-geodesic'
 linearOrder=S['linearOrder']
 X=[]
 for h in H:
  h0=cv(h)
  x,rx=nball(scale(a,h0**(p+1)),m,spd and linearOrder>p)
  w,rw=nball(scale(vadd(a,scale(b,h0)),h0**(p+1)),m,spd and linearOrder>p+1)
  X.append({'principal':x,'principalRadius':rx,'twoGrade':w,'twoGradeRadius':rw})
 for q in (11,24,53):
  U=series_ball(P,*TQ[q],y,3);d=[vsub(tuple(w[n]for w in U),tuple(cv(x[n])for x in truth))for n in range(1,4)]
  for h,z in zip(H,X):
   h0=cv(h);r=vadd(scale(d[0],h0),vadd(scale(d[1],h0**2),scale(d[2],h0**3)))
   v,rv=nball(r,m)
   z['signedLeak3/'+str(q)]=v;z['signedLeak3Radius/'+str(q)]=rv
 return X
def process(m,T,S,refs,selector=None):
 global wt
 ctx.prec=448
 P=Program(m);N=max(z['order']+2 for z in S.values());H=list(map(Q,m['steps']))
 O=[];V=[];checks=[];fails=[];contexts=[]
 t0=time.monotonic()
 for i,st in enumerate(m['states']):
  y=tuple(map(Q,st['y']));Y=tuple(map(cv,y));tr=tay(P,y,N);ctxs={}
  for q in (11,24,53):
   with G.context(precision=q):yq=tuple(Q(G.mpfr(v))for v in y)
   E,d=diffs(P,yq);r,s=rho(P,d,yq,m);ctxs[q]={'rho':float(r),'slopeRMS':s,'y':yq}
  contexts.append({str(q):{k:z[k]for k in ('rho','slopeRMS')}for q,z in ctxs.items()})
  PP={}
  for k,z in T.items():
   if selector and k not in selector:continue
   TA,S0,TQ,Tb=z
   PP[k]=method_predictions(m,P,Y,H,TA,Tb,S[k],tr)
   for j,h in enumerate(H):
    ref=refs[i,j];arg=dict(method=k,state=i,step=j)
    try:
     d,o,ee=actual(m,P,Y,y,h,S0,TQ,ref,ctxs)
     fails.extend([dict(**arg,**e)for e in ee])
     exact=step_ball(P,*TA,Y,cv(h))
     X=vsub(exact,tuple(cv(Q(x))for x in d))
     # This is a rigorous enclosure of the exact radical step discrepancy.
     assert all(float(abs(x).upper())<1e-75*(1+abs(float(y0))) for x,y0 in zip(X,y)),(m['id'],k,i,j,'exact radical vs MPFR')
     bound=max(float(abs(x).upper())for x in X)
     o.update(arg,exactRadicalStepAbsMaxBound=bound)
     O.append(o)
     if i==0 and j in (0,2):
      # In SPD, the exact step of every algebraic tableau is scalar R
      # applied to its generalized eigenvalues. Verify the identity on each
      # method independently with its own exact algebraic R.
      if m['id']=='spd-affine-geodesic':
       ring,tt=load(D[k]);basis=ring.arb_basis();R=[ring.evaluate(list(map(Q,x)),basis)for x in S[k]['R']]
       W=tuple(tuple(cv(x)for x in row)for row in mats(st['factor']));L=list(map(Q,st['eigenvalues']))
       def ev(x):
        r=arb(0)
        for a in reversed(R):r=r*x+a
        return r-1
       a=[ev(cv(h*x))for x in L];b=[x*cv(l)for x,l in zip(a,L)]
       F=lambda q:matmul(matmul(W,[[q[i]if i==j else arb(0)for j in range(len(q))]for i in range(len(q))]),trans(W))
       v=sympack(F(a))+sympack(F(b))
       assert all((x-u).contains(0)for x,u in zip(exact,v)),(k,'SPD exact polynomial')
      checks.append(dict(**arg,radicalMPFRDifferenceBound=bound))
    except (ArithmeticError,ZeroDivisionError,ValueError)as e:fails.append(dict(**arg,phase='intended',reason=str(e)))
  V.append({'state':i,'predictions':PP,'trueTaylorGradesChecked':N})
  print(m['id'],i,'records',len(O),'fails',len(fails),'seconds',round(time.monotonic()-t0,2),flush=True)
 return {'id':m['id'],'observations':O,'fails':fails,'checks':checks,'contexts':contexts},{'id':m['id'],'states':V}
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--prior',type=Path,required=True);ap.add_argument('--model',type=int);ap.add_argument('--method',action='append')
 a=ap.parse_args();sys.path.append(str(a.prior.resolve()))
 from models import Program,mats,matmul,diag,trans,sympack
 from jets import tay,diffs,rho,wt
 from sample import run,rmserr
 design=json.load(open('design.json'))
 for n,d in design['priorHashes'].items():assert sha(a.prior/n)==d,(n,'prior changed')
 D=json.load(open('external-tables.json'));S=gzread('scores.json.gz');ctx.prec=448
 T={}
 for k,z in D.items():
  r,t=load(z);Tq={q:roundT(r,t,q)for q in (11,24,53)}
  T[k]=(ball_table(r,t),roundT(r,t,320),Tq,{q:rational_ball_table(v)for q,v in Tq.items()})
 R={z['id']:{(v['state'],v['step']):v for v in z['references']}for z in gzread(a.prior/'references.json.gz')}
 O=[];V=[]
 for m in json.load(open(a.prior/'models.json')):
  if a.model is not None and m['index']!=a.model:continue
  z,v=process(m,T,S,R[m['id']],a.method)
  suffix='-'+str(m['index']) if a.model is not None else ''
  O.append(z);V.append(v)
  gzwrite('observations'+suffix+'.json.gz',O);gzwrite('predictions'+suffix+'.json.gz',V)
