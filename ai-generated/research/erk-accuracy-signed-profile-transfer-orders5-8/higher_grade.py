#!/usr/bin/env python3
"""Signed multigrade B-series checks using the already computed jets.
No new ODE solves and no fitted empirical weights. Grade-n residuals exact rational."""
from transfer import *
from hierarchy import weights
def main():
    D=read(B/'holdout-jets.json.gz');models=[x for x in D['holdout']if x['actual']is not None]
    out={}
    for p in ORDERS:
        names=METHODS[p];Q={}
        for m in names:
            w=weights(INV[m]['tab']);Q[m]={q:np.array([float(fac(t)*w(t)-1)for t in TR[q]])for q in range(p,max(ORDERS)+1)}
        for div in (1,2):
            errors={};zero={};unresolved={};a={}
            for q in range(p,max(ORDERS)+1):
                Y=[]
                for sp in models:
                    L0=D['jets'][sp['id']];h=float(G.mpq(sp['h'])/div);dim=len(sp['variables']);vec=np.zeros((dim,len(names)));base=np.zeros(len(names))
                    for k in range(p,q+1):
                        L=np.array(L0[str(k)]['relativeMap']);R=np.stack([Q[m][k]for m in names]);u=h**(k-p)
                        vec+=u*L@R.T;base+=u*np.linalg.norm(L,axis=0)@abs(R.T)
                    v=np.linalg.norm(vec,axis=0)/math.sqrt(dim);base/=math.sqrt(dim);z=np.where((base>0)&(v<=1e-12*base),np.nan,v)
                    Y.append(z)
                vv=np.array(Y);a[q]=vv;zero[q]=int((vv==0).sum());unresolved[q]=int((~np.isfinite(vv)).sum())
            actual=np.array([[float(sp['actual'][str(div)][m][0])if not sp['actual'][str(div)][m][1]else np.nan for m in names]for sp in models])
            for label,ii in [('all',list(range(len(names)))),('published',[i for i,m in enumerate(names)if INV[m]['group']=='published'])]+[('fixed-R-'+str(k+1),[names.index(m)for m in v['methods']])for k,v in enumerate(read(B/'profile-ranks.json')[str(p)]['fixedStabilityPolynomials'])]:
                N=[names[i]for i in ii];pairs=[(i,j)for i,j in combinations(range(len(N)),2)if INV[N[i]]['family']!=INV[N[j]]['family']];wp=bw([pair_key(N[i],N[j])for i,j in pairs]);w=bw([case_key(s)for s in models])
                y=target_pair(actual[:,ii],pairs)
                errors[label]={str(q+1):metrics(y,target_pair(z[:,ii],pairs),w,wp)for q,z in a.items()}
            out[f'p{p}/H{div}']=dict(zeroPrincipalOrTail=zero,unresolved=unresolved,results=errors)
            if div==2:
                for k,ss in errors.items():
                    print(p,k,[(j,round(v['rank'],6),round(v['logR2'],6)if v['logR2']is not None else None,round(v['logCoverage'],5)if v['logCoverage']is not None else None)for j,v in ss.items()],flush=True)
    (B/'higher-grade.json').write_text(json.dumps(out,separators=(',',':'),sort_keys=True,allow_nan=False)+'\n')
if __name__=='__main__':main()
