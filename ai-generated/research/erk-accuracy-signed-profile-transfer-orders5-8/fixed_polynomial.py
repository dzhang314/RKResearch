#!/usr/bin/env python3
"""Fixed-polynomial check on the existing synthetic ERK5(6) family:
19 genuinely external cached gap responses instead of older atlas training models.
Both alpha panels are related controls, not 16 independently constructed methods."""
from transfer import *
from collect import GAP
from matched import tableau,U
from hierarchy import weights
import gmpy2 as G
from math import sqrt
def orth(a):
    z=np.asarray(a,float);z=z-z.mean(axis=0);u,s,_=np.linalg.svd(z,full_matrices=False)
    return u[:,s>1e-11*max(s[0],1e-300)]
def main():
    D=read(B/'holdout-jets.json.gz');ag=np.load(CV/'atlas-grams.npz');pa=read(CV/'principal-atlas.json')
    R,E,co,g,*_=principal_arrays(5)
    prior=gram_source(5,D['training'],R,co,ag,pa,{})
    sp=D['holdout'];L=[np.array(D['jets'][z['id']]['5']['relativeMap'])for z in sp]
    gap=read(GAP/'matched-local.json.gz');assert tuple(gap['u'])==U
    jj=[i for i,z in enumerate(sp)if z['study']=='gap'];models=[sp[i]for i in jj];assert len(jj)==19
    pairs=list(combinations(range(len(U)),2));wp=np.ones(len(pairs))/len(pairs);w=bw([case_key(s)for s in models])
    out={}
    for j,alpha in enumerate(('1/720','1/1000')):
        A=[tableau(G.mpq(u),G.mpq(alpha))for u in U];rr=[[fac(t)*weights(tab)(t)-1 for t in TR[5]]for tab in A]
        ee=[[v/(fac(t)*sym(t))for v,t in zip(z,TR[5])]for z in rr];sq=scalar_exact(ee,g)
        r=np.array(rr,float);e=np.array(ee,float);S=np.array(sq,float);P=np.zeros_like(e)
        for k,g0 in enumerate(g):P[:,g0]=S[:,k,None]/len(g0)
        K=e-P
        assert all(len(tab[1])==6 for tab in A)
        # Exact scalar chain coefficient equality at every degree.
        for tab in A:
            ar,bb=tab;vv=[G.mpq(1)]*6;pol=[G.mpq(1)]
            for _ in range(6):
                pol.append(sum(a*b for a,b in zip(bb,vv)));vv=[sum(a*b for a,b in zip(row,vv))for row in ar]
            assert pol==[G.mpq(1,math.factorial(k))for k in range(6)]+[G.mpq(alpha)]
        scores=method_scores(r,e,S,P,K,TR[5]);pr=np.array([contraction(x,r)for x in L]);comp=np.array([contraction(x,P*co)for x in L])
        act=np.array([next(q[2][j]for q in gap['cases'][z['id']]['matched']if q[:2]==[0,2])for z in models],float)
        Y=target_pair(act,pairs);pred={k:target_pair(np.broadcast_to(a,(len(jj),len(U))),pairs)for k,a in scores.items()}
        pred['full-principal']=target_pair(pr[jj],pairs);pred['scalar-projected-principal']=target_pair(comp[jj],pairs)
        resp0=[]
        for t0 in prior:
            Q=t0['Q'];v=np.einsum('ij,jk,ik->i',r,Q,r)
            v=np.maximum(v,0)
            resp0.append(dict(t0,principal=np.sqrt(v)))
        for k in ('relative','conventional'):
            z=empirical_gram(prior,r,co,k);pred['atlas-Gram-'+k]=target_pair(np.broadcast_to(z,(len(jj),len(U))),pairs)
            arr=[]
            for s in models:
                exclude=CROSS[dom(s)];arr.append(empirical_gram([u for u in prior if dom(u['spec'])not in exclude],r,co,k))
            pred['domain-excluded-atlas-Gram-'+k]=target_pair(np.array(arr),pairs)
        comp0=response_transfer(act,pr[jj],resp0,list(range(len(U))),pairs,wp,models)
        PP=orth(r);aa=[];bb=[];ranks=[]
        for x,yy,s in zip(pr[jj],act,models):
            u=direction(x*x)
            if u is None:aa.append(np.nan);ranks.append(np.full(len(U),np.nan));bb.append(np.nan)
            else:
                v=PP@(PP.T@u);aa.append(float(v@v));ranks.append(v);q=direction(yy*yy);bb.append(float(np.sum((q@PP)**2))if q is not None else np.nan)
        result={k:metrics(Y,v,w,wp)for k,v in pred.items()}
        xx=[[a*b for i,a in enumerate(v)for b in v[i:]]for v in rr]
        out[alpha]=dict(exactSignedRank=exactrank(rr)[0],centeredRank=exactrank([[a-b for a,b in zip(z,rr[0])]for z in rr[1:]])[0],
                        exactScalarQuotientRank=exactrank(sq)[0],quadraticPanelRank=exactrank(xx)[0],
                        actualModels=len(models),principalModels=len(sp),scores=result,
                        allPrincipal={k:metrics(target_pair(pr,pairs),target_pair(np.broadcast_to(v,(len(sp),len(U))),pairs),bw([case_key(z)for z in sp]),wp)for k,v in scores.items()},
                        signedDirectionEnergy=kvmeans(np.array(aa),models),signedDirectionActualEnergy=kvmeans(np.array(bb),models),
                        signedProjectionRank=metrics(Y,target_pair(np.array(ranks),pairs),w,wp,True),responsePCA=comp0)
        print(alpha,'rank',out[alpha]['exactSignedRank'],out[alpha]['centeredRank'],'quadratic',out[alpha]['quadraticPanelRank'],'signed projection',out[alpha]['signedDirectionEnergy'],flush=True)
        for k in ('relative-max','relative-L2','conventional-L2','scalar-signature-L2','scalar-projected-principal','atlas-Gram-relative','atlas-Gram-conventional','domain-excluded-atlas-Gram-relative','full-principal'):
            z=result[k];print(k,z['rank'],z['logR2'],z['logCoverage'],flush=True)
    (B/'fixed-polynomial.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n')
if __name__=='__main__':main()
