#!/usr/bin/env python3
"""Check whether small slope-difference denominators and higher tails explain two-grade misses."""
from study import *
def run(p,D,T10,models):
    N=METHODS[p];dims=len(N);P=list(range(p+1,11));Rs={n:[]for n in P}
    for m in N:
        W=weights(INV[m]['tab'])
        for n in P:Rs[n].append([float(fac(t)*W(t)-1)for t in trees(n)])
    Rs={k:np.array(v)for k,v in Rs.items()}
    h=np.array([[float(G.mpq(z['h'])/div)for z in models]for div in MESH]);A=np.array([[[float(z['actual'][str(div)][m][0])/(float(G.mpq(z['h'])/div)**(p+1))if not z['actual'][str(div)][m][1]else np.nan for m in N]for z in models]for div in MESH])
    pred={q:[]for q in P}
    for j,z in enumerate(models):
        i=z['id'];L={n:(np.array(D['jets'][i][str(n-1)]['relativeMap'])if n<10 else np.array(T10['maps'][i]['relativeMap']))for n in P}
        vv={n:L[n]@Rs[n].T for n in P}
        ss={n:np.linalg.norm(L[n],axis=0)@abs(Rs[n].T) for n in P}
        d=math.sqrt(len(L[P[0]]));out=defaultdict(list)
        for h0 in h[:,j]:
            V=0;S=0
            for q in P:
                V=V+h0**(q-p-1)*vv[q];S=S+h0**(q-p-1)*ss[q]
                u=np.linalg.norm(V,axis=0);out[q].append(np.where((S>0)&(u<=1e-12*S),np.nan,u/d))
        for q in P:pred[q].append(out[q])
    pred={k:np.array(v).transpose(1,0,2)for k,v in pred.items()}
    out={};w=old.bw([old.case_key(z)for z in models]);gr=[('all',list(range(dims))),('published',[i for i,m in enumerate(N)if INV[m]['group']=='published'])]
    gr.extend((f'fixed-R-{j+1}',[N.index(m)for m in x['methods']])for j,x in enumerate(read(PREV/'profile-ranks.json')[str(p)]['fixedStabilityPolynomials']))
    for k,ii in gr:
        nn=[N[i]for i in ii];pairs=[(i,j)for i,j in combinations(range(len(ii)),2)if params(nn[i])[0]!=params(nn[j])[0]]
        wp=old.bw([old.pair_key(nn[i],nn[j])for i,j in pairs]);a=A[:,:,ii];Y=to_pair(a,pairs,a.shape);rr={}
        for q in P:
            z=to_pair(pred[q][:,:,ii],pairs,a.shape);m={str(div):old.metrics(Y[im],z[im],w,wp)for im,div in enumerate(MESH)};m.update(slopes(Y,z,w,wp));rr[str(q)]=m
        out[k]=rr
        print(p,k,[(q,round(r['2']['logR2'],4),round(r['1']['logR2'],4),round(r['pairStepResponse']['R2'],4)if r['pairStepResponse']['R2']is not None else None)for q,r in rr.items()],flush=True)
    return out
if __name__=='__main__':
    D=read(PREV/'holdout-jets.json.gz');T10=read(HERE/'grade10.json.gz');models=[z for z in D['holdout']if z['actual']is not None]
    z={str(p):run(p,D,T10,models)for p in ORDERS}
    (HERE/'tail-check.json').write_text(json.dumps(z,separators=(',',':'),allow_nan=False,sort_keys=True)+'\n')
