"""High-precision check of a numerical lift direction, not an exact order certificate."""
import json,subprocess,hashlib,os
from pathlib import Path
import mpmath as mp
mp.mp.dps=100
root=Path(__file__).parent
assert hashlib.sha256((root/'Zhang10.txt').read_bytes()).hexdigest()=='9d0d4d02c123a3b554c5d7bd2fea77e86f7b80b69cb52f514f8a42fa85f64879'
T=json.loads(subprocess.check_output(['node','-e',"const {build}=require('./interval.cjs');let x=require('fs').readFileSync('Zhang10.txt','utf8').trim().split(/\\s+/);console.log(JSON.stringify(build(x,null,0,9).T))"],cwd=root,text=True))
x=list(map(mp.mpf,(root/'Zhang10.txt').read_text().split()));A=[x[i*(i-1)//2:i*(i+1)//2] for i in range(16)];c=list(map(mp.fsum,A));b=x[120:];W=[];V=[]
for t in T:
 W.append([mp.fprod(V[j][i] for j in t['kids']) for i in range(16)]);V.append([mp.fdot(a,W[-1][:i]) for i,a in enumerate(A)])
idx={t['name']:i for i,t in enumerate(T)};ext={t['kids'][0]:i for i,t in enumerate(T) if len(t['kids'])==1}
names=["()","(())","(()())","((()))","(()()()())","(()()()()()())","((()()))","(()(()()))","(((()())))","((()()()()()))","(()(((()()))))","(()()())","(((()()()())))","((((()()))))"]
J=[i for i in range(16) if i not in (9,14)];U=mp.matrix([[W[idx[t]][j] for j in J] for t in names]);K=[]
for f in (9,14):
 a=mp.lu_solve(U,mp.matrix([-W[idx[t]][f] for t in names]));K.append([mp.mpf(i==f) if i in (9,14) else a[J.index(i)] for i in range(16)])

def targets(z,w,beta):
 v=[k+beta*l for k,l in zip(*K)];h=[u/(a-z) for u,a in zip(v,c)];j=[u/(a-w) for u,a in zip(v,c)];h0=mp.fsum(h);j0=mp.fsum(j);p=[mp.fdot(a,h)/h0 for a in W];q=[mp.fdot(a,j)/j0 for a in W];d=[(a-b)/(z-w) for a,b in zip(h,j)]+[-h0/(z-w),j0/(z-w)];return d,p,q

def raw(z,w,beta,i):
 d,p,q=targets(z,w,beta);t=T[i];return mp.fdot(W[i],d[:16])+d[16]*mp.fprod(p[ext[j]] for j in t['kids'])+d[17]*mp.fprod(q[ext[j]] for j in t['kids'])
z=mp.mpf('.01');w=mp.mpf('.03444');beta=mp.findroot(lambda b:raw(z,w,b,idx['((()())(((()()))))']),(.17,.18));
def lin_solve(M,y,optimize=False,difference=None,envelope=False):
 # Full-pivot elimination on augmented system. Deliberately ignore numerical pivots below 1e-65.
 R=[row[:]+[v] for row,v in zip(M,y)];cols=list(range(len(M[0])));n=len(cols);k=0
 while k<n:
  mag,i,j=max((abs(R[i][j]),i,j) for i in range(k,len(R)) for j in range(k,n))
  if mag<mp.mpf('1e-65'):break
  R[i],R[k]=R[k],R[i];cols[j],cols[k]=cols[k],cols[j]
  for row in R:row[j],row[k]=row[k],row[j]
  pivot=R[k][k];R[k]=[v/pivot for v in R[k]]
  for i in range(k+1,len(R)):
   h=R[i][k];R[i]=[v-h*u for v,u in zip(R[i],R[k])]
  k+=1
 a=[mp.mpf(0)]*n
 for i in range(k-1,-1,-1):a[cols[i]]=R[i][-1]-mp.fsum(R[i][j]*a[cols[j]] for j in range(i+1,k))
 if optimize:
  # Nullspace vectors of the retained numerical rank block.
  import numpy as np
  from scipy.optimize import linprog
  null=[]
  for f in range(k,n):
   u=[mp.mpf(0)]*n;u[cols[f]]=1
   for i in range(k-1,-1,-1):u[cols[i]]=-mp.fsum(R[i][j]*u[cols[j]] for j in range(i+1,n))
   null.append(u)
  N=np.array(null,dtype=float).T;a0=np.array(a,dtype=float);r=n-k;I=np.eye(n);Z=np.zeros((n,1));
  # Minimize max(sum(abs(row17)),sum(abs(row18))) over the affine lift.
  H=np.vstack([np.hstack([N,-I,Z]),np.hstack([-N,-I,Z]),np.r_[np.zeros(r),np.ones(16),np.zeros(17),-1],np.r_[np.zeros(r),np.zeros(16),np.ones(17),-1]])
  rhs=np.r_[-a0,a0,0,0];eq=None;target=None
  if difference is not None:
   # Fix b17 and calibrate the degree-ten tall-tree signal to the
   # primary degree-eleven tall-tree defect. With b17 fixed this is linear.
   d=difference;v=[mp.mpf(1)]*16;chain=[v]
   for i in range(10):v=[mp.fdot(row,v[:j]) for j,row in enumerate(A)];chain.append(v)
   target_chain=mp.fdot(b,chain[10])-1/mp.factorial(11)
   coeff=[d[16]*v+d[17]*a[-1]*w for v,w in zip(chain[8],chain[7])]+[d[17]*v for v in chain[8]]+[mp.mpf(0)]
   target=[mp.mpf(0),target_chain-mp.fdot(d[:16],chain[9])-mp.fdot(coeff,a)]
   eq=[[u[-1] for u in null],[mp.fdot(coeff,u) for u in null]]
   # Rescale equality rows for floating-point LP, then enforce at high precision.
   if envelope:eq=eq[:1];target=target[:1]
   E=np.array(eq,dtype=float);g=np.array(target,dtype=float);sc=np.max(abs(E),axis=1);active=sc>1e-50
   if any((~active)&(abs(g)>1e-50)):raise ValueError('incompatible calibration')
   eq=[eq[i] for i in range(len(eq)) if active[i]];target=[target[i] for i in range(len(target)) if active[i]]
   equalities=np.hstack([E[active]/sc[active,None],np.zeros((sum(active),n+1))]);rhs_eq=g[active]/sc[active]
  else:equalities=None;rhs_eq=None
  objective=np.r_[np.zeros(r+n),1];bounds=[(None,None)]*r+[(0,None)]*(n+1)
  if envelope:
   # At fixed coupling all scalar stability-difference coefficients are affine.
   def stop(t):return [mp.mpf(0)]*16 if t>=len(chain) else chain[t]
   while len(chain)<18:
    v=[mp.fdot(row,chain[-1][:j]) for j,row in enumerate(A)];chain.append(v)
   coeffs=[];constant=[]
   for j in range(10,19):
    g=[d[16]*v+d[17]*a[-1]*w for v,w in zip(stop(j-2),stop(j-3))]+[d[17]*v for v in stop(j-2)]+[mp.mpf(0)]
    coeffs.append([mp.fdot(g,u) for u in null]);constant.append(mp.fdot(g,a)+mp.fdot(d[:16],stop(j-1)))
   radius=float(os.environ.get("RK_ENVELOPE_RADIUS","4.7"));grid=np.linspace(0,radius,round(radius*1000)+1);power=np.array([(-1)**j*grid**(j-10) for j in range(10,19)]).T
   L=power@np.array(coeffs,dtype=float);v0=power@np.array(constant,dtype=float)
   Rcoef=[mp.fdot(b,chain[j-1]) for j in range(11,17)]
   def realerr(x):
    t=mp.mpf(str(x));return abs(mp.fsum((Rcoef[j-11]-1/mp.factorial(j))*(-1)**j*t**(j-10) for j in range(11,17))-mp.fsum((-1)**j*t**(j-10)/mp.factorial(j) for j in range(17,50)))
   want=np.array([float(realerr(t))*1.05+1e-9 for t in grid]);candidates=[]
   for sign in (-1,1):
    G=np.hstack([-sign*L*1e6,np.zeros((len(grid),n+1))]);h=(sign*v0-want)*1e6
    rr=linprog(objective,A_ub=np.vstack([H,G]),b_ub=np.r_[rhs,h],A_eq=equalities,b_eq=rhs_eq,bounds=bounds,method='highs')
    if rr.success:candidates.append(rr)
   if not candidates:raise RuntimeError('no sampled envelope feasible')
   res=min(candidates,key=lambda rr:rr.fun)
  else:res=linprog(objective,A_ub=H,b_ub=rhs,A_eq=equalities,b_eq=rhs_eq,bounds=bounds,method='highs')
  if not res.success:raise RuntimeError(res.message)
  free=[mp.mpf(str(v)) for v in res.x[:r]]
  if eq:
   from itertools import combinations
   kq=len(eq);cols2=max(combinations(range(r),kq),key=lambda idx:abs(mp.det(mp.matrix([[row[i] for i in idx] for row in eq]))))
   e=mp.matrix([t-mp.fdot(row,free) for t,row in zip(target,eq)]);delta=mp.lu_solve(mp.matrix([[row[i] for i in cols2] for row in eq]),e)
   for i,dv in zip(cols2,delta):free[i]+=dv
  a=[v+mp.fdot(free,[u[i] for u in null]) for i,v in enumerate(a)]
 return a,k

def check(z,w,optimize=False,calibrate=False,envelope=False):
 d,p,q=targets(z,w,beta);err=mp.fdot(b,[a**10 for a in c])-mp.mpf(1)/11;scale=err/mp.fdot(d,[a**10 for a in c+[z,w]]);d=[a*scale for a in d];M=[];y=[]
 for j,t in enumerate(T):
  if t['k']<=7:M.extend([W[j]+[mp.mpf(0)]*17,[mp.mpf(0)]*16+W[j]+[p[j]]]);y.extend([p[ext[j]],q[ext[j]]])
  if t['k']<=8:M.append([d[16]*a for a in W[j]]+[d[17]*a for a in W[j]]+[d[17]*p[j]]);y.append(-mp.fdot(W[ext[j]],d[:16]))
 a,rank=lin_solve(M,y,optimize,d if calibrate or envelope else None,envelope);rows=A+[a[:16],a[16:]];VV=[];WW=[]
 for t in T:
  ww=[mp.fprod(VV[j][i] for j in t['kids']) for i in range(18)];WW.append(ww);VV.append([mp.fdot(r,ww[:i]) for i,r in enumerate(rows)])
 return dict(clocks=[str(z),str(w)],gain=mp.nstr(mp.fsum(map(abs,d)),20),max_tap=mp.nstr(max(map(abs,a)),20),rank=rank,max_homogeneous_residual=mp.nstr(max(abs(mp.fdot(d,ww)) for ww in WW),15),max_linear_residual=mp.nstr(max(abs(mp.fdot(row,a)-rhs) for row,rhs in zip(M,y)),15),clock_error=mp.nstr(max(abs(mp.fsum(rows[16])-z),abs(mp.fsum(rows[17])-w)),15),new_rows=[[mp.nstr(v,82) for v in r] for r in rows[16:]],difference=[mp.nstr(v,82) for v in d])
if __name__=='__main__':
 import sys
 calibrate='--calibrate-chain' in sys.argv
 envelope='--envelope' in sys.argv
 optimize='--small-taps' in sys.argv or calibrate or envelope
 pairs=[('.01','.03444'),('.01','.99'),('.000166643','.648172806')]
 if optimize:pairs += [('.002081738','.082989471'),('.000776356','.113362182'),('.000364605','.651053605')]
 if envelope and "RK_ENVELOPE_FIXTURE" in os.environ:pairs=[pairs[int(os.environ["RK_ENVELOPE_FIXTURE"])]]
 print(json.dumps(dict(beta=mp.nstr(beta,82),checks=[check(mp.mpf(z),mp.mpf(w),optimize,calibrate,envelope) for z,w in pairs]),indent=2))
