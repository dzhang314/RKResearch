"""Independent mathematical reference maps with Arb/exact Taylor enclosure receipts."""
from core import *
from models import *
import argparse
from flint import arb,fmpq,ctx
def aq(x):
 x=Q(x);return arb(fmpq(int(x.numerator),int(x.denominator)))
def rq(x):
 a,b=x.man_exp();return Q(int(a))*Q(2)**int(b)
def abounds(x):return rq(x.lower()),rq(x.upper())
def enclosure(z):
 r=[abounds(a)for a in z];c=[(a+b)/2 for a,b in r];return c,max((b-a)/2 for a,b in r)
def qr_reference(m,s,h):
 X=[list(map(Q,s['y'][2*i:2*i+2]))for i in range(4)]
 A=mats(m['parameters']['matrix']);B=eye(4);E=B
 for k in range(1,4):
  B=matmul(B,A);E=madd(E,B,h**k/math.factorial(k))
 assert not any(flat(matmul(B,A)))
 Y=matmul(E,X);a,b=map(list,zip(*Y));a,b=list(map(aq,a)),list(map(aq,b))
 an=sum(x*x for x in a).sqrt();v=[x/an for x in a];p=sum(x*y for x,y in zip(v,b))
 w=[x-p*y for x,y in zip(b,v)];wn=sum(x*x for x in w).sqrt();assert an>0 and wn>0
 w=[x/wn for x in w];return enclosure(flat(trans([v,w])))
def spd_reference(m,s,h):
 W=mats(s['factor']);l=list(map(Q,s['eigenvalues']));B=[[aq(v)for v in r]for r in W]
 e=[aq(h*x).exp()for x in l];V=[aq(x)*v for x,v in zip(l,e)]
 F=lambda a:matmul(matmul(B,[[x if i==j else arb(0)for j,x in enumerate(a)]for i in range(len(a))]),trans(B))
 return enclosure(sympack(F(e))+sympack(F(V)))
def path_reference(m,s,h):
 y=list(map(Q,s['y']));l0=y[3];mu=aq(y[4])*aq(-h).exp();ml,mh=abounds(mu)
 costs=list(map(Q,m['parameters']['cost']))
 # The function sum mu/(c_i-lambda)-1 is strictly increasing in lambda,
 # and the root decreases with mu. Exact rational sign bisection at both endpoints.
 def root(M):
  a=l0;b=min(costs)-M
  f=lambda x:sum(M/(c-x)for c in costs)-1
  assert f(a)<0 and b>a and f(b)>0
  while b-a>Q(1,2**280):
   u=(a+b)/2;v=f(u)
   if v==0:return u,u
   if v<0:a=u
   else:b=u
  assert f(a)<0 and f(b)>0
  return a,b
 lo=root(mh)[0];hi=root(ml)[1];assert lo<=hi<min(costs)
 a=[ml/(c-lo)for c in costs]+[lo,ml];b=[mh/(c-hi)for c in costs]+[hi,mh]
 assert all(x<=y for x,y in zip(a,b))
 return [(x+y)/2 for x,y in zip(a,b)],max((y-x)/2 for x,y in zip(a,b))
def up(x):
 with G.context(precision=96,round=G.RoundUp):return str(Q(G.mpfr(x)))
def conv(a,b):
 R=[Q(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b):
    if y:R[i+j]+=x*y
 return R
def mons(R):return sorted({k[:i]for r in R for k in r for i in range(2,len(k)+1)},key=lambda k:(len(k),k))
def series(R,y,h,N,bits):
 M=mons(R)
 with G.context(precision=bits):
  F=G.mpfr;zero=F(0);X=[[F(a)]for a in y];h=F(h);V={k:[]for k in M};T=[[(k,F(v))for k,v in r.items()]for r in R]
  def seq(k):return X[k[0]]if len(k)==1 else V[k]
  for n in range(N):
   for k in M:
    a,b=seq(k[:-1]),X[k[-1]];V[k].append(sum((a[j]*b[n-j]for j in range(n+1)),zero))
   def term(k):return seq(k)[n]if k else int(n==0)
   dx=[h*sum((v*term(k)for k,v in r),zero)/(n+1)for r in T]
   for a,v in zip(X,dx):a.append(v)
 return X
def certify(R,y,h,X,m):
 X=[list(map(Q,r))for r in X];N=len(X[0])-1;d=len(y);tube=Q(1,64)
 V={():[Q(1)]};V.update({(i,):r for i,r in enumerate(X)})
 for k in mons(R):V[k]=conv(V[k[:-1]],X[k[-1]])
 mag=[sum(map(abs,r))+tube for r in X];eta=L=Q(0);start=max(abs(r[0]-v)for r,v in zip(X,y))
 for i,r in enumerate(R):
  residual=[Q(0)]*(3*N+1)
  for j in range(N):residual[j]=(j+1)*X[i][j+1]
  lip=Q(0)
  for k,a in r.items():
   for j,v in enumerate(V[k]):residual[j]-=h*a*v
   for q,j in enumerate(k):lip+=abs(h*a)*math.prod(mag[l]for l in k[:q]+k[q+1:])
  eta=max(eta,sum(map(abs,residual)));L=max(L,lip)
 exponent=int(G.ceil(2*L));radius=(start+eta)*Q(2)**exponent
 assert radius<tube,(m['id'],float(radius))
 ix=range(NS)if m['id'].startswith('smooth-shallow')else range(d)
 positivity=min(X[i][0]-sum(map(abs,X[i][1:]))-radius for i in ix);assert positivity>0
 return [sum(r)for r in X],radius,{'kind':'exact Taylor residual tube','degree':N,'residualBound':float(eta),
   'growthExponent':exponent,'lip':float(L),'positivityLower':float(positivity)}
def truth(m,s,h,R):
 y=list(map(Q,s['y']))
 if m['id']=='continuous-qr-nonnormal':fun=qr_reference
 elif m['id']=='spd-affine-geodesic':fun=spd_reference
 elif m['id']=='lp-logarithmic-central-path':fun=path_reference
 else:fun=None
 if fun:
  ctx.prec=336;c,r=fun(m,s,h);ctx.prec=416;d,z=fun(m,s,h)
  err=max(abs(a-b)for a,b in zip(c,d));assert err<=r+z
  rec={'kind':'rigorous analytic reference via Arb (central path rational bisection)','alternateRadius':float(z),'alternateDifference':float(err)}
 else:
  for N in (40,56,72,96):
   X=series(R,y,h,N,384);c,r,rec=certify(R,y,h,X,m)
   if r<Q(1,10**56):break
  else:raise ArithmeticError(('reference radius',m['id'],float(r)))
  with G.context(precision=448):
   Z=series(R,y,h,N+8,448);d=[Q(sum(v,G.mpfr(0)))for v in Z]
  err=max(abs(a-b)for a,b in zip(c,d));assert err<Q(1,10**52);rec['alternateDifference']=float(err)
 assert r<Q(1,10**54),(m['id'],float(r))
 return dict(endpoint=qstr(c),radiusUpper=up(r),radiusFloat=float(r),**rec)
def main():
 a=argparse.ArgumentParser();a.add_argument('--model',type=int);q=a.parse_args()
 from scipy.integrate import solve_ivp
 import numpy as np
 Z=[]
 for m in models():
  if q.model is not None and m['index']!=q.model:continue
  P=Program(m);R=P.polynomial();F=P.evaluator(float);out=[];st=__import__('time').monotonic()
  for k,s in enumerate(m['states']):
   y=np.array(list(map(float,map(Q,s['y']))));h0=float(Q(m['steps'][0]))
   test=solve_ivp(lambda t,y:np.array(F(y)),(0,h0),y,method='DOP853',rtol=5e-14,atol=2e-16,t_eval=[h0]);assert test.success
   for j,h in enumerate(map(Q,m['steps'])):
    z=truth(m,s,h,R)
    if not j:
     err=float(max(abs(test.y[:,-1]-np.array(list(map(float,map(Q,z['endpoint'])))))))
     assert err<1e-10*(1+max(abs(y)));z['independentDOP853Difference']=err
    out.append(dict(state=k,step=j,**z))
  z={'id':m['id'],'references':out};gzwrite(BASE/f'reference-{m["index"]}.json.gz',z);Z.append(z)
  print(m['id'],len(out),'max radius',max(a['radiusFloat']for a in out),'seconds',round(__import__('time').monotonic()-st,1),flush=True)
 if q.model is None:gzwrite(BASE/'references.json.gz',Z)
if __name__=='__main__':main()
