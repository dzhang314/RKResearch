"""Numerical proposal only; exact.py independently certifies the answer."""
from gram import *
from exact import normalized,D
import numpy as np,time
from scipy import sparse
def objective(H,q):
 c=np.zeros(len(H.pos))
 for i in range(len(q)):
  for j in range(i+1):
   c[H.index(H.n,i,j)]=-(q[i]/D)*(q[j]/D)*(1 if i==j else 2)
 return c
def unpack(H,x,z,ys):
 M={k:np.zeros((d,d))for k,d in H.d.items()}
 for (k,i,j),v in zip(H.pos,x):M[k][i,j]=M[k][j,i]=v
 L={k:np.zeros(d)for k,d in H.d.items()}
 for (k,i),a in zip(H.diags,z):L[k][i]=a
 return M,L,ys[len(H.d):]
def cvx(H,q):
 from cvxopt import matrix,spmatrix,solvers
 solvers.options['show_progress']=False
 solvers.options['abstol']=1e-9;solvers.options['reltol']=1e-9;solvers.options['feastol']=1e-9
 solvers.options['maxiters']=120
 N=len(H.pos);C=objective(H,q);Gl=spmatrix(1.,list(range(len(H.diags))),[H.index(k,i,i)for k,i in H.diags],(len(H.diags),N))
 Gs=[];hs=[]
 for a,b,ix in H.blocks:
  d=len(ix);rows=[];cols=[];vals=[]
  for j in range(d):
   for i in range(d):
    rows.append(i+j*d);cols.append(H.index(a,i,j));vals.append(-1.)
    if b:
     rows.append(i+j*d);cols.append(H.index(b,ix[i],ix[j]));vals.append(1.)
  Gs.append(spmatrix(vals,rows,cols,(d*d,N)));hs.append(matrix(0.,(d,d)))
 st=time.monotonic()
 r=solvers.sdp(matrix(C),(Gl),matrix(1.,(len(H.diags),1)),Gs=Gs,hs=hs)
 assert r['x']is not None and r['zl']is not None
 Y=[np.asarray(z,dtype=float)for z in r['zs']]
 X,L,Y=unpack(H,list(r['x']),list(r['zl']),Y)
 return X,L,Y,{'solver':'CVXOPT','status':r['status'],'seconds':time.monotonic()-st,'numericalPrimal':-float(r['primal objective']),
    'numericalDual':-float(r['dual objective']),'gap':float(r['gap']),'iterations':int(r['iterations'])}
def scsrun(H,q,eps=2e-7,max_iters=40000):
 import scs
 N=len(H.pos);rows=[];cols=[];vals=[];b0=[];r=0
 for k,i in H.diags:
  rows.append(r);cols.append(H.index(k,i,i));vals.append(1.);b0.append(1.);r+=1
 ds=[];root2=math.sqrt(2)
 for a,b,ix in H.blocks:
  d=len(ix);ds.append(d)
  for j in range(d):
   for i in range(j,d):
    w=1. if i==j else root2
    rows.append(r);cols.append(H.index(a,i,j));vals.append(-w)
    if b:rows.append(r);cols.append(H.index(b,ix[i],ix[j]));vals.append(w)
    b0.append(0.);r+=1
 A=sparse.coo_matrix((vals,(rows,cols)),shape=(r,N)).tocsc()
 st=time.monotonic()
 z=scs.solve({'A':A,'b':np.array(b0),'c':objective(H,q)},{'l':len(H.diags),'s':ds},
      eps_abs=eps,eps_rel=eps,max_iters=max_iters,verbose=False,normalize=True)
 v=z['y'];Y=[];o=len(H.diags)
 for d in ds:
  a=np.zeros((d,d))
  for j in range(d):
   for i in range(j,d):
    a[i,j]=a[j,i]=v[o]/(1. if i==j else root2);o+=1
  Y.append(a)
 X,L,Y=unpack(H,z['x'],v[:len(H.diags)],Y);r=z['info']
 return X,L,Y,{'solver':'SCS','status':r['status'],'seconds':time.monotonic()-st,'numericalPrimal':-float(r['pobj']),
   'numericalDual':-float(r['dobj']),'gap':float(r['gap']),'iterations':int(r['iter']),
   'primalResidual':float(r['res_pri']),'dualResidual':float(r['res_dual'])}
