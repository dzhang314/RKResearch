import numpy as np, scipy.linalg as la
from scipy.integrate import solve_ivp
from itertools import product
import subprocess,sys,json,math,os
from collections import defaultdict
def coeff(t,adv,k):return 4*(1+.5*np.sin(13*t)),adv*(1+.4*np.cos(7*t)),k*(1+.25*np.cos(11*t))
def rhs(t,y,adv,k):
 d,a,q=coeff(t,adv,k);f=-(2*d+a)*y-q*y**3;f[1:]+=(d+a)*y[:-1];f[:-1]+=d*y[1:];return f
def read(out):
 lines=iter(out.splitlines());s,n=map(int,next(lines).split())
 v=lambda:np.fromstring(next(lines),sep=' ')
 A=np.stack([v() for _ in range(s)]);b=v();c=v();y=v();steps=[]
 for line in lines:
  _,t,h,*cnt=line.split();end=v();st=np.stack([v() for _ in range(s)])
  steps.append((float(t),float(h),list(map(int,cnt)),y,end,st[:,0],st[:,1:]));y=end
 return A,b,c,steps
def reference(A,b,h,y,ts,adv,k,return_slopes=False):
 ss=[]
 for i,t in enumerate(ts):
  p=y+h*sum((A[i,j]*ss[j] for j in range(i)),np.zeros_like(y));g=h*A[i,i];d,a,q=coeff(t,adv,k)
  Y=p.copy()
  for it in range(20):
   r=Y-p-g*rhs(t,Y,adv,k)
   J=np.zeros((3,len(y)));J[0,1:]=-g*d;J[2,:-1]=-g*(d+a);J[1]=1+g*(2*d+a+3*q*Y**2)
   dx=la.solve_banded((1,1),J,r);Y-=dx
   if np.linalg.norm(dx)<2e-15*max(1,np.linalg.norm(Y)):break
  else:raise RuntimeError('Newton')
  ss.append(rhs(t,Y,adv,k))
 out=Y if np.array_equal(b,A[-1]) else y+h*np.asarray(b)@np.stack(ss)
 return (out,np.stack(ss)) if return_slopes else out
def residual(A,b,h,y,ts,st,adv,k,ded,return_slopes=False):
 ss=[];ds=[]
 for i,t in enumerate(ts):
  p=y+h*sum((A[i,j]*ss[j] for j in range(i)),np.zeros_like(y))
  f=rhs(t,st[i],adv,k);d=st[i]-p-h*A[i,i]*f;ds.append(d)
  ss.append((st[i]-p)/(h*A[i,i]) if ded else f)
 out=st[-1] if np.array_equal(b,A[-1]) else y+h*np.asarray(b)@np.stack(ss)
 return (np.linalg.norm(ds),out,np.stack(ss)) if return_slopes else (np.linalg.norm(ds),out)
gains=((1.11803399,1.),(3.74556773,3.68889743),(62.35462259,64.58393817))
def run(args):
 meth,ded,adv,k,profile,tol,pc,ncoef=args
 cmd=[sys.argv[1],*map(str,args)]
 p=subprocess.run(cmd,capture_output=True,text=True,timeout=30)
 if p.returncode:return dict(args=args,failed=p.stderr[-200:])
 A,b,c,steps=read(p.stdout);resnorm=[];err=[];bound=[];mismatch=[];local=[]
 sel={0,len(steps)//2,len(steps)-1}
 for j,(t,h,cnt,y,end,ts,st) in enumerate(steps):
  if not np.allclose(ts,t-h+h*c,rtol=0,atol=2e-14):raise ValueError('stage times')
  d,out=residual(A,b,h,y,ts,st,adv,k,ded)
  ref=reference(A,b,h,y,ts,adv,k)
  resnorm.append(d);err.append(np.linalg.norm(out-ref));bound.append(gains[meth][ded]*d);mismatch.append(np.linalg.norm(out-end))
  if j in sel:
   f=lambda t,x:rhs(t,x,adv,k)
   flow=solve_ivp(f,(t-h,t),y,method='DOP853',rtol=2e-13,atol=2e-15).y[:,-1]
   local.append((j,err[-1],float(np.linalg.norm(ref-flow))))
  # check actual stored coefficients are close enough to exact source at scale of error
 if max(np.array(err)-np.array(bound))>5e-12:raise ValueError(('bound',args,max(np.array(err)-np.array(bound))))
 t,h,cnt,y,end,ts,st=steps[-1]
 f=lambda t,x:rhs(t,x,adv,k)
 true=solve_ivp(f,(0,.5),steps[0][3],method='DOP853',rtol=2e-13,atol=2e-15).y[:,-1]
 rat=[e/d for e,d in zip(err,bound) if d>1e-13]
 return dict(args=args,steps=len(steps),counts=cnt,global_error=float(np.linalg.norm(end-true)),max_solve_error=max(err),max_residual=max(resnorm),max_output_mismatch=max(mismatch),max_bound_excess=max(np.array(err)-np.array(bound)),median_bound_fraction=float(np.median(rat)) if rat else None,max_bound_fraction=max(rat) if rat else None,local=local)
if __name__=='__main__':
 # 3 methods, both modes, 2 mechanisms, 2 profiles, 2 adaptivity tolerances,
 # 2 preconditioner conditions = 96 runs. Nonlinear tolerance coefficient fixed.
 for meth,ded,kind,profile,tol,pc in product(range(3),range(2),range(2),range(2),(1e-3,1e-5),range(2)):
  adv,k=((0,1),(20,5))[kind]
  rec=run((meth,ded,adv,k,profile,tol,pc,.1))
  print(json.dumps(rec),flush=True)
