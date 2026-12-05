"""Can another ODE study predict rankings of the SAME established methods without a theoretical score?
An estimator-independent diagnostic; these are NOT cold-start predictions for new tableaux.
"""
from coldstart import *
def consensus(ch,fold):
    ix={'trunc':4,'coeff':5,'arith':7}[ch];qv=[53] if ch=='trunc' else [11,24,53];N=len(keys);K=len(pairs)
    E=np.array([[[data[k[-1],m,q][ix] for m in ms] for q in qv] for k in keys]);ia=[ms.index(m) for m,n in pairs];ib=[ms.index(n) for m,n in pairs];Y=np.sign(E[:,:,ia]-E[:,:,ib]);R=rankdata(E,axis=-1);rankdiff=R[:,:,ia]-R[:,:,ib]
    learned={k:np.empty_like(Y) for k in ('perQ-majority','perQ-meanRank','pooledQ-majority','pooledQ-meanRank')};KL=np.array([k[fold] for k in keys]);C=bw(keys)
    for g in sorted(set(KL)):
        use=np.where(KL!=g)[0];test=np.where(KL==g)[0];W=bw([keys[i] for i in use]);A=W@Y[use].reshape(len(use),-1);A=A.reshape(len(qv),K);B=W@rankdiff[use].reshape(len(use),-1);B=B.reshape(len(qv),K)
        for lab,M in [('majority',A),('meanRank',B)]:
            learned['perQ-'+lab][test]=np.sign(np.where(abs(M)<1e-12,0,M))
            mm=M.mean(axis=0);learned['pooledQ-'+lab][test]=np.sign(np.where(abs(mm)<1e-12,0,mm))
    ans={}
    for id,M in learned.items():
        ans[id]={}
        for panel,j in [('all',np.ones(K,bool)),('positive',np.array([ss[a]['sumB']==1 and ss[b]['sumB']==1 for a,b in pairs]))]:
            S=Y[:,:,j];ok=(1+S*M[:,:,j])/2;pw=bw([(fam,) for fam,v in zip(ppair,j) if v]);w=C[:,None,None]*pw[None,None,:]*(S!=0)
            ans[id][panel]=dict(correct=float((w*ok).sum()/w.sum()),byQ={str(q):float((w[:,i,:]*ok[:,i,:]).sum()/w[:,i,:].sum()) for i,q in enumerate(qv)},byStudy={k:float((w[[i for i,r in enumerate(keys) if r[0]==k]]*ok[[i for i,r in enumerate(keys) if r[0]==k]]).sum()/w[[i for i,r in enumerate(keys) if r[0]==k]].sum()) for k in set(r[0] for r in keys)})
    return ans
if __name__=='__main__':
    a={gr+'/'+c:consensus(c,fold) for gr,fold in [('source',0),('domain',1)] for c in ('trunc','coeff','arith')}
    for g in ('source','domain'):
        for c in ('trunc','coeff','arith'):
            q=a[g+'/'+c];print(g,c,'perQ-pair/meanRank; pooledQ-pair/meanRank =',[[round(q[x][p]['correct'],4) for x in ('perQ-majority','perQ-meanRank','pooledQ-majority','pooledQ-meanRank')] for p in ('all','positive')])
    if args.output:args.output.write_text(json.dumps(a,sort_keys=True,indent=1)+'\n')
