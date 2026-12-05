#!/usr/bin/env python3
"""Within-family two-grade diagnostics on fixed-alpha six-stage order-five controls.
No family-held-out result is possible inside this single construction family."""
from modified import *
from matched import tableau,U
def run():
    D=read(PREV/'holdout-jets.json.gz');src=read(GAP/'matched-local.json.gz')
    models=[z for z in D['holdout']if z['study']=='gap'];assert len(models)==19;p=5;H,cols,chain=transport(p)
    L=maps(D,None,models,p);h=np.array([[float(G.mpq(z['h'])/div)for z in models]for div in MESH]);pairs=list(combinations(range(len(U)),2));wp=np.ones(len(pairs))/len(pairs);w=old.bw([old.case_key(z)for z in models])
    out={}
    for j,alpha in enumerate(('1/720','1/1000')):
        tabs=[tableau(G.mpq(u),G.mpq(alpha))for u in U];exact,R,E,scale=residuals(tabs,p);m0,t0=exact_modified(exact,scale,cols);M=np.array(m0,float)
        Z=[a+b for a,b in zip(*exact)];C=lambda a:[[v-u for v,u in zip(z,a[0])]for z in a[1:]]
        z={'principalRank':prof.exactrank(exact[0])[0],'principalCenteredRank':prof.exactrank(C(exact[0]))[0],
           'jointRank':prof.exactrank(Z)[0],'jointCenteredRank':prof.exactrank(C(Z))[0],'scores':{}}
        act=np.array([[np.array(next(v[2][j]for v in src['cases'][sp['id']]['matched']if v[:2]==[0,div]))/(float(G.mpq(sp['h'])/div)**6)for sp in models]for div in MESH])
        Y=to_pair(act,pairs,act.shape);raw=magnitudes(R,L,h)[0]
        pred={**raw}
        LC=[(a*scale[0],b*scale[1])for a,b in L]
        for label,X,mod,LL,HH in [('relative',R,[R[0],M*scale[1]],L,scale[1][:,None]*H/scale[0][None,:]),('conventional',E,[E[0],M],LC,H)]:
            sc=np.array([[np.linalg.norm(a)/math.sqrt(len(a)),np.linalg.norm(b)/math.sqrt(len(b))]for a,b in LL])
            pred.update({label+'/raw/'+k:v for k,v in scalar_context(X,sc,h).items()})
            T=[b@HH for a,b in LL];grid=[[(a+h[im,c]*t,b)for c,((a,b),t)in enumerate(zip(LL,T))]for im in range(2)]
            sc=np.array([[[np.linalg.norm(a)/math.sqrt(len(a)),np.linalg.norm(b)/math.sqrt(len(b))]for a,b in GG]for GG in grid])
            pred.update({label+'/modified/'+k:v for k,v in scalars(mod,sc,h).items()})
            modoracle=all_oracles(mod,grid,h)
            assert np.allclose(raw['signed-two-grade'],modoracle['signed-two-grade'],rtol=1e-8,atol=1e-300,equal_nan=True)
            if label=='relative':
                for k,v in modoracle.items():pred['modified/'+k]=v
        for k,v in pred.items():
            x=to_pair(v,pairs,act.shape);r={str(div):old.metrics(Y[im],x[im],w,wp)for im,div in enumerate(MESH)};r.update(slopes(Y,x,w,wp));z['scores'][k]=r
        z['negativeStepResponse']=actual_negative(Y,w,wp);out[alpha]=z
        print(alpha,'ranks',z['principalRank'],z['principalCenteredRank'],z['jointRank'],z['jointCenteredRank'],flush=True)
        for k in ('relative/raw/principal','relative/raw/unit-two-grade','relative/modified/unit-two-grade','relative/raw/context-two-L2','relative/modified/context-two-L2','signed-two-grade'):
            r=z['scores'][k];print(k,r['2']['logR2'],r['pairStepResponse']['R2'],flush=True)
    (HERE/'synthetic.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n')
if __name__=='__main__':run()
