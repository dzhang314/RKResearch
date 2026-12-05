#!/usr/bin/env python3
"""Canonical modified-vector-field defect through grade p+2, and heldout compression.
All numerical trajectories/step errors and jets are previously stored."""
from study import *
from functools import lru_cache
from hierarchy import size
@lru_cache(None)
def key(t):return (size(t),trees(size(t)).index(t))
def canon(v):return tuple(sorted(v,key=key))
@lru_cache(None)
def grafts(t):
    # Add a leaf at every vertex, counting multiplicity for same rooted shape.
    cnt=Counter({canon(t+((),)):1})
    for j,u in enumerate(t):
        for a,q in grafts(u).items():cnt[canon(t[:j]+(a,)+t[j+1:])]+=q
    assert sum(cnt.values())==size(t)
    return cnt
def scalar_graft_check(t,gs):
    # For a scalar autonomous field, the F_t monomial has arity counts nu.
    # Its derivative along f replaces one factor f^(k) by f^(k+1) and
    # multiplies by f, once per vertex. Independent exact combinatorial check.
    a=prof.arities(t);a0=Counter()
    for k,x in enumerate(a):
        if not x:continue
        v=list(a)+[0];v[k]-=1;v[k+1]+=1;v[0]+=1
        while len(v)>1 and v[-1]==0:v.pop()
        a0[tuple(v)]+=x
    a1=Counter()
    for u,x in gs.items():a1[prof.arities(u)]+=x
    assert a0==a1,(t,a0,a1)
def transport(p):
    t0,t1=trees(p+1),trees(p+2);ix={t:j for j,t in enumerate(t1)}
    columns=[];H=np.zeros((len(t1),len(t0)))
    for j,t in enumerate(t0):
        gs=grafts(t);scalar_graft_check(t,gs);v=Counter(gs);v[(t,)]+=1
        assert sum(v.values())==p+2
        row=[(ix[u],G.mpq(c,2))for u,c in v.items()]
        columns.append(row)
        for k,c in row:H[k,j]=float(c)
    # For chain on linear f, H coefficient must be exactly one.
    j0=next(i for i,t in enumerate(t0)if fac(t)==math.factorial(p+1))
    j1=next(i for i,t in enumerate(t1)if fac(t)==math.factorial(p+2))
    assert H[j1,j0]==1 and sum(H[j1,:])==1
    return H,columns,(j0,j1)
def exact_modified(exact,scale,columns):
    # Factors t! sigma(t) are small enough for exact conversion; never round
    # an algebraic coefficient in constructing this rational shear.
    assert all(0<v<2**53 and v==int(v) for c in scale for v in c)
    c0,c1=[[G.mpq(int(v))for v in c]for c in scale]
    M=[];T=[]
    for a,b in zip(*exact):
        e0=[v/c for v,c in zip(a,c0)];e1=[v/c for v,c in zip(b,c1)]
        h=[G.mpq(0)]*len(b)
        for j,column in enumerate(columns):
            for k,v in column:h[k]+=v*e0[j]
        m=[u-v for u,v in zip(e1,h)];M.append(m);T.append(h)
        assert all(u+v==e for u,v,e in zip(m,h,e1))
    return M,T
def rankdata_exact(exact,modified,ii):
    Y=[exact[0][i]+exact[1][i]for i in ii];Z=[exact[0][i]+modified[i]for i in ii]
    k=prof.exactrank(Y)[0];j=prof.exactrank(Z)[0];assert k==j
    return dict(rawJointRank=k,modifiedJointRank=j)
def all_oracles(x,grid,hs):
    out={k:[]for k in ('transported-leading','modified-correction','modified-magnitude-RMS','modified-magnitude-sum','signed-two-grade')}
    for im,GG in enumerate(grid):
        rows={k:[]for k in out}
        for c,(a,b)in enumerate(GG):
            h=hs[im,c];U=a@x[0].T;V=h*(b@x[1].T);d=math.sqrt(len(a))
            u=np.linalg.norm(U,axis=0)/d;v=np.linalg.norm(V,axis=0)/d
            rows['transported-leading'].append(u);rows['modified-correction'].append(v)
            rows['modified-magnitude-RMS'].append(np.hypot(u,v));rows['modified-magnitude-sum'].append(u+v)
            rows['signed-two-grade'].append(score_projected(x[0],x[1],(a,b),h))
        for k,v in rows.items():out[k].append(v)
    return {k:np.array(v)for k,v in out.items()}
def scalars(x,sc,hs):
    a,b=map(normrows,x);u=sc[:,:,0,None]*a;v=hs[:,:,None]*sc[:,:,1,None]*b
    return {'principal':a,'independent-next':b,'unit-two-grade':np.hypot(a,b),
            'context-two-L2':np.hypot(u,v),'context-two-L1':u+v,'context-two-max':np.maximum(u,v),
            'context-transported-principal':u}
def report(p,names,ii,mode,exact,R,E,M,H,scale,L,hs,actual,models):
    pairs=[(i,j)for i,j in combinations(range(len(ii)),2)if params(names[ii[i]])[0]!=params(names[ii[j]])[0]]
    if not pairs:return None
    N=[names[i]for i in ii];shape=actual[:,:,ii].shape;y=to_pair(actual[:,:,ii],pairs,shape)
    w=old.bw([old.case_key(z)for z in models]);wp=old.bw([old.pair_key(N[i],N[j])for i,j in pairs])
    pred={};ret={};dims={};tr={};dm={};stat={}
    LC=[(a*scale[0],b*scale[1])for a,b in L]
    # H maps conventional grade coefficients into the next grade; the
    # relative coordinate representation is diag(scale1) H diag(scale0)^−1.
    HR=scale[1][:,None]*H/scale[0][None,:]
    raw= magnitudes([z[ii]for z in R],L,hs)[0]['signed-two-grade']
    for label,x,LL,h0 in [('relative',[R[0],M*scale[1]],L,HR),('conventional',[E[0],M],LC,H)]:
        # Independent grade p+2 correction; the method-specific transport
        # is exactly reconstructed by the known tree map.
        TH=[b@h0 for a,b in LL]
        grid=[[(a+hs[im,c]*T,b)for c,((a,b),T)in enumerate(zip(LL,TH))]for im in range(2)]
        sc=np.array([[[np.linalg.norm(a)/math.sqrt(len(a)),np.linalg.norm(b)/math.sqrt(len(b))]for a,b in GG]for GG in grid])
        sel=[z[ii]for z in x];orac=all_oracles(sel,grid,hs)
        # Mathematical identity of the two-coordinate systems, including all
        # physical cross-grade cancellation at both meshes.
        assert np.allclose(orac['signed-two-grade'],raw,rtol=5e-10,atol=1e-300,equal_nan=True),(p,label)
        if label=='relative':
            for k,v in orac.items():pred[k]=to_pair(v,pairs,shape)
        for k,v in scalars(sel,sc,hs).items():pred[label+'/'+k]=to_pair(v,pairs,shape)
        d0=dominate(sel,pairs);dm[label]={str(div):dominance_metric(y[im],d0,w,wp)for im,div in enumerate(MESH)}
        P,A,dd,tt=family_cv(names,ii,pairs,x,grid,hs,sc,mode,dynamic=True)
        for k,v in P.items():pred[label+'/'+k]=v
        for k,v in A.items():
            W=w[:,None,None]*wp[None,:,None]/2;z=v[1];ok=np.isfinite(z)
            ret[label+'/'+k]={'fineModifiedProfileSkill':float(np.sum(W*np.where(ok,z,0))/np.sum(W*ok))if ok.any()else None,
                             'minimum':float(np.nanmin(z))if ok.any()else None}
        dims[label]=dd;tr[label]=tt
        d=[normrows(z)for z in sel];stat[label]={'norms':{'principal':dict(zip(N,d[0].tolist())),'independentNext':dict(zip(N,d[1].tolist()))}}
        # Bound on the truncated two-grade physical error, not uncomputed tail.
        z=pred['signed-two-grade'];u=pred[label+'/context-two-L1'];ok=np.isfinite(z)
        assert np.all(z[ok]<=u[ok]*(1+1e-11))
    summary={};groups={'all':list(range(len(models)))}
    groups.update({tag:[j for j,z in enumerate(models)if z['study']==tag]for tag in sorted({z['study']for z in models})})
    for name,jj in groups.items():
        W=old.bw([old.case_key(models[j])for j in jj]);q={}
        for k,v in pred.items():
            o={str(div):old.metrics(y[im,jj],v[im,jj],W,wp)for im,div in enumerate(MESH)};o.update(slopes(y[:,jj],v[:,jj],W,wp));q[k]=o
        summary[name]=q
    return {'methods':N,'reports':summary,'profileRetention':ret,'basisDimensions':dims,'trainMethodRanges':tr,'normDominance':dm,'intrinsic':stat}
def runmod(p,D,T10,models):
    names=METHODS[p];tabs=[INV[m]['tab']for m in names];exact,R,E,scale=residuals(tabs,p);L=maps(D,T10,models,p);H,cols,chain=transport(p)
    m0,t0=exact_modified(exact,scale,cols);M=np.array(m0,float);T=np.array(t0,float)
    # Matrix replay and exact scalar linear log(R) identity.
    assert np.max(abs(T-E[0]@H.T))<1e-12*max(np.max(abs(T)),1e-300)
    j,k=chain
    for a,b,z in zip(exact[0],exact[1],m0):
        assert z[k]==b[k]/math.factorial(p+2)-a[j]/math.factorial(p+1)
    out=dict(treeCounts=[H.shape[1],H.shape[0]],nonzeroH=int(np.count_nonzero(H)),scalarGraftChecks=H.shape[1],
             normRatioIndependentNextToRaw=dict(zip(names,(normrows(M)/normrows(E[1])).tolist())),
             normRatioTransportToRaw=dict(zip(names,(normrows(T)/normrows(E[1])).tolist())),ranks={},panels={})
    hs=np.array([[float(G.mpq(z['h'])/div)for z in models]for div in MESH])
    actual=np.array([[[float(z['actual'][str(div)][m][0])/(float(G.mpq(z['h'])/div)**(p+1))if not z['actual'][str(div)][m][1]else np.nan for m in names]for z in models]for div in MESH])
    groups=[('all',list(range(len(names))),'all'),('published',[i for i,m in enumerate(names)if INV[m]['group']=='published'],'published')]
    if p in (5,6):
        for s in sorted({params(m)[1]for m in names}):
            groups.append(('stages-'+str(s),[i for i,m in enumerate(names)if params(m)[1]==s],'stage'))
    for j,fx in enumerate(read(PREV/'profile-ranks.json')[str(p)]['fixedStabilityPolynomials']):
        groups.append(('fixed-R-'+str(j+1),[names.index(m)for m in fx['methods']],'all'))
    for label,ii,mode in groups:
        z=report(p,names,ii,mode,exact,R,E,M,H,scale,L,hs,actual,models)
        if z is None:continue
        out['panels'][label]=z;out['ranks'][label]=rankdata_exact(exact,m0,ii)
        print('p',p,label,'joint rank',out['ranks'][label],flush=True)
        for k in ('relative/unit-two-grade','conventional/unit-two-grade','relative/context-two-L2','conventional/context-two-L2','transported-leading','modified-magnitude-RMS','signed-two-grade','relative/principal/3','relative/joint-unit/3','relative/joint-context/3','conventional/joint-unit/3','conventional/joint-context/3'):
            q=z['reports']['all'][k];print(' ',k,'fine',q['2']['logR2'],'pairStep',q['pairStepResponse']['R2'],flush=True)
    return out
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--orders',nargs='+',type=int,default=list(ORDERS));a.add_argument('--output',type=Path,default=HERE/'modified.json.gz');op=a.parse_args()
    D=read(PREV/'holdout-jets.json.gz');T10=read(HERE/'grade10.json.gz')if 8 in op.orders else None;models=[z for z in D['holdout']if z['actual']is not None]
    out={}
    for p in op.orders:
        out[str(p)]=runmod(p,D,T10,models)
        with gzip.GzipFile(op.output,'wb',mtime=0)as f:f.write(json.dumps(out,separators=(',',':'),allow_nan=False,sort_keys=True).encode())
