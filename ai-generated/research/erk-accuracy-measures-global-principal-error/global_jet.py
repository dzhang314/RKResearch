#!/usr/bin/env python3
"""Global principal-error operators from old polynomial true-flow caches.
Integrates only the variational propagator, not RK trajectories. Numerical
interpolation/quadrature convergence checks; no rigorous enclosures claimed."""
from pathlib import Path
import sys,math,json,gzip
from collections import defaultdict
import numpy as np
from scipy.interpolate import BPoly
from scipy.integrate import solve_ivp
from numpy.polynomial.legendre import leggauss
H=Path(__file__).resolve().parent
COV=next((p for p in (H.parent/'coverage',H.parent/'erk-accuracy-measures-geometry-coverage') if (p/'path_coverage.py').is_file()),None)
if COV is None:raise RuntimeError('coverage packet missing')
sys.path.insert(0,str(COV))
from path_coverage import (jet_batch,polynomial_rows,read_case,norm_gram)
from coverage import form_matrix,compare,capacity,novelty
from hierarchy import trees,fac,sym,weights,Q
def splines(rows,ts,x,deriv):
    D=jet_batch(rows,x);der=[np.asarray(x)]
    for k in range(1,deriv+1):der.append(sum(D(t)*math.factorial(k)/(fac(t)*sym(t)) for t in trees(k)))
    data=np.stack(der,axis=1);return BPoly.from_derivatives(ts,data)
def jac(rows,x):
    d=len(x);J=np.zeros((d,d))
    for i,row in enumerate(rows):
        for a,mon in row:
            f=float(a)
            if len(mon)==1:J[i,mon[0]]+=f
            if len(mon)==2:
                j,k=mon;J[i,j]+=f*x[k];J[i,k]+=f*x[j]
    return J
def quadnodes(ts,q):
    x,w=leggauss(q);a=ts[:-1];b=ts[1:];t=(a+b)[:,None]/2+(b-a)[:,None]*x[None,:]/2
    ws=(b-a)[:,None]*w[None,:]/2
    return t.ravel(),ws.ravel()
def compute(rows,ts,x,T,ps,deriv=4,quad=6,tol=2e-12,chunk=72):
    d=x.shape[1];cut=np.searchsorted(ts,T+1e-12)
    ts=ts[:cut];x=x[:cut];assert abs(ts[-1]-T)<1e-10
    s=splines(rows,ts,x,deriv)
    def fun(t,Z):return (-Z.reshape(d,d)@jac(rows,s(t))).ravel()
    ivp=solve_ivp(fun,(T,0.),np.eye(d).ravel(),rtol=tol,atol=tol*.1,method='DOP853',dense_output=True)
    if not ivp.success:raise RuntimeError(ivp.message)
    t,w=quadnodes(ts,quad);ret={p:np.zeros((d,len(trees(p+1)))) for p in ps}
    for k in range(0,len(t),chunk):
        tt=t[k:k+chunk];ww=w[k:k+chunk];J=ivp.sol(tt).T.reshape(len(tt),d,d);D=jet_batch(rows,s(tt))
        for p in ps:
            L=np.stack([D(z)/(fac(z)*sym(z)) for z in trees(p+1)],axis=2)
            ret[p]+=np.einsum('nij,njk,n->ik',J,L,ww,optimize=True)
    return ret,ivp.nfev
def main(base):
    sys.path.insert(0,str(base));import problems as P,tables
    ps=(5,6,7,8);M={p:{} for p in ps};records={};inv=tables.load()
    r={}
    for n,d in inv.items():
        p=d['p'];w=weights(d['tab']);r[n]=np.array([float(fac(t)*w(t)-1) for t in trees(p+1)])
    for sp in P.specs:
        rows=polynomial_rows(sp,P)
        if rows is None:continue
        ts,x=read_case(base,sp);scale=np.array([float(Q(s)) for s in sp.get('scale',[1]*sp['dim'])])
        D0=jet_batch(rows,x[:1]);rec={}
        for horizon,T in [('short',sp['times'][0]),('long',sp['times'][-1])]:
            # Two independent interpolation orders and quadrature rules, plus
            # tighter integration on the higher-order interpolant.
            A,na=compute(rows,ts,x,T,ps,deriv=3,quad=4,tol=1e-10)
            B,nb=compute(rows,ts,x,T,ps,deriv=4,quad=8,tol=1e-12)
            rec[horizon]={'T':T,'nfev':[na,nb],'orders':{}}
            for p in ps:
                a=A[p]/scale[:,None];b=B[p]/scale[:,None];qb=form_matrix(b)
                assert qb is not None
                ql=form_matrix(np.array([D0(t)[0]/(fac(t)*sym(t))/scale for t in trees(p+1)]).T)
                gn=float(np.linalg.norm(a-b)/max(np.linalg.norm(b),1e-300))
                qr=float(np.linalg.norm(form_matrix(a)-qb))
                scores={}
                for n,d in inv.items():
                    if d['p']!=p:continue
                    pa=np.linalg.norm(a@r[n])/math.sqrt(len(scale));pb=np.linalg.norm(b@r[n])/math.sqrt(len(scale))
                    cn=float(np.linalg.norm(b,axis=0)@abs(r[n])/math.sqrt(len(scale)))
                    scores[n]=[float(pb),float(abs(pa-pb)),float(pb/cn) if cn else None]
                rec[horizon]['orders'][str(p)]={'relative_operator_disagreement':gn,'gram_disagreement':qr,
                                         'local_global_cosine':compare(ql,qb),'principal_global_per_method':scores}
                M[p][sp['key']+'/'+horizon]=qb
        records[sp['key']]=rec
        print(sp['key'],'max relative operator disagreement',max(o['relative_operator_disagreement']for d in rec.values()for o in d['orders'].values()),flush=True)
    print('global capacities')
    for p,v in M.items():
        for h in ('short','long'):
            xs=[q for name,q in v.items() if name.endswith('/'+h)];print(p,h,capacity(xs))
    (H/'global-results.json').write_text(json.dumps(records,sort_keys=True,indent=1)+'\n')
    np.savez_compressed(H/'global-grams.npz',**{f'p{p}/{n}':v for p,d in M.items()for n,v in d.items()})
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
