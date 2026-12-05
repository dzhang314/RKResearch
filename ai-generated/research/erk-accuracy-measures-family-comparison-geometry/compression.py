#!/usr/bin/env python3
"""Comparison-direction geometry on held-out domains, no new ODE solves.

Not a universal predictor: projections require the held-out principal
loss direction. Quantifies the dimension needed to express task geometry.
"""
import numpy as np,math,json,sys,os,statistics as st
from pathlib import Path
from collections import defaultdict
from fractions import Fraction as F
from heldout import (load4,load5,prepare,mean_nested,sign_matrix,R4)
B=Path(__file__).resolve().parent
def orth(X):
    X=np.asarray(X,float);X=X-X.mean(axis=0)
    u,s,v=np.linalg.svd(X,full_matrices=False);k=sum(s>1e-10*s[0])if len(s)and s[0]>0 else 0
    return u[:,:k]
def pair_rank(x,y):
    n=len(x);ii=np.triu_indices(n,1);v=sign_matrix(y)[ii];u=sign_matrix(x)[ii];keep=v!=0
    return float(((1+v[keep]*u[keep])/2).mean())if np.any(keep) else None
def clock4(names):
    D=json.loads((R4/'tables.json').read_text())['methods']
    x=[(sum(map(F,D[n]['tableau'][0][1])),sum(map(F,D[n]['tableau'][0][2])))for n in names]
    return np.array(x,float)
def clock5(names,a):
    u=list(map(F,names));al=F(a);return np.array([(x,240*al/(2-5*x))for x in u],float)
def main_group(label,names,R,raw,n,clock):
    rows,z,ties=prepare(raw,R)
    rows=[r for r in rows if r['unit']is not None]
    X=np.array(R,float);c=orth(clock);rr=orth(X);xx=orth(np.einsum('ij,ik->ijk',X,X).reshape(len(X),-1))
    def projection_energy(P,rows):
        return float(mean_nested([{**r,'energy':float(np.sum((r['unit']@P)**2))}for r in rows],'energy'))
    print(label,'exact-panel observed linear rank (numerical, known bounds)',rr.shape[1],'quadratic contrast rank',xx.shape[1])
    print('principal direction energy in clock span / residual span / quadratic loss span',*[projection_energy(P,rows)for P in (c,rr,xx)])
    domains=sorted(set(r['domain']for r in rows));out={};mx=xx.shape[1]
    for dom in domains:
        tr=[r for r in rows if r['domain']!=dom];te=[r for r in rows if r['domain']==dom]
        # covariance of unit comparison directions, uncentered across tasks:
        # a subspace through zero represents loss differences.
        M=mean_nested([{**r,'outer':np.outer(r['unit'],r['unit'])}for r in tr],'outer')
        eig,V=np.linalg.eigh(M);P=V[:,::-1]
        bases={'clocks':c,'linear-residual':rr,'full-principal':np.eye(len(names))}
        for k in range(1,mx+1):bases['PCA-'+str(k)]=P[:,:k]
        result={}
        for key,Q in bases.items():
            vals=[];ranks=[];worst=1.;finite=[]
            for s in te:
                x=s['unit'];y=Q@(Q.T@x);e=float(np.sum(y*y));worst=min(worst,e)
                r=dict(s,energy=e);vals.append(r)
                z=pair_rank(y,s['actual'][2]);
                if z is not None:ranks.append(dict(s,rank=z))
                # How much actual fine finite-step comparison direction
                # lies in the same subspace, regardless of principal mismatch?
                v=s['actual'][2];v=v/v.mean()-1;nn=np.linalg.norm(v)
                if nn>1e-10:finite.append(dict(s,energy=float(np.sum((v@Q/nn)**2))))
            result[key]=dict(principalEnergy=float(mean_nested(vals,'energy')),worstEnergy=worst,
                             actualFineEnergy=float(mean_nested(finite,'energy')) if finite else None,
                             rankFine=float(mean_nested(ranks,'rank')) if ranks else None)
        out[dom]=result
    summary={}
    for k in next(iter(out.values())):
        a=[d[k]for d in out.values()];summary[k]={'principalEnergy':st.mean(v['principalEnergy']for v in a),
                                                'worstEnergy':min(v['worstEnergy']for v in a),
                                                'actualFineEnergy':st.mean(v['actualFineEnergy']for v in a if v['actualFineEnergy'] is not None),
                                                'rankFine':st.mean(v['rankFine']for v in a if v['rankFine'] is not None)}
        print(' ',k,{x:round(v,6)for x,v in summary[k].items()})
    return {'panelRank':int(xx.shape[1]),'clockEnergy':projection_energy(c,rows),'linearResidualEnergy':projection_energy(rr,rows),'LODO':summary,'byDomain':out}
def main():
    R4=load4();a=load5('1/720');b=load5('1/1000')
    out={'ERK4':main_group('ERK4',*R4,clock4(R4[0])),
       'ERK5-1/720':main_group('ERK5 1/720',*a,clock5(a[0],'1/720')),
       'ERK5-1/1000':main_group('ERK5 1/1000',*b,clock5(b[0],'1/1000'))}
    (B/'compression-results.json').write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
