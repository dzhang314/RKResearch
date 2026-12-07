#!/usr/bin/env python3
"""Replay signed discrete defect propagation along already certified true paths.

No evaluated trajectory from a studied RK method is regenerated. Local formal
series at true-flow nodes and numerical variational transitions only.
"""
import argparse,collections,gzip,hashlib,itertools,json,math,sys,time
from pathlib import Path
import numpy as np
import gmpy2 as G
from flint import arb,arb_series,ctx
Q=G.mpq
MEM="erk-accuracy-memory-electrodiffusion-holdout/"
PATH="erk-accuracy-signed-adaptive-cost/"
STATS="erk-accuracy-scorecard-revalidation/"
FORMATS=(11,24,53,113)
PIN={}
R=None
S=None
P=None
RUN=None
def canonical(x):
    return (json.dumps(x,sort_keys=True,separators=(",",":"),allow_nan=False)+"\n").encode()
def source(name):
    p=R/name
    PIN[name]=hashlib.sha256(p.read_bytes()).hexdigest()
    return p
def read(name):
    p=source(name)
    return json.load(gzip.open(p,"rt") if p.suffix==".gz" else p.open())
def configure(repo):
    global R,S,P,RUN
    R=Path(repo).resolve()
    for n in ("program.py","run.py"):
        source(MEM+n)
    source(STATS+"revalidate.py")
    sys.path[:0]=[str(R/MEM),str(R/STATS)]
    import program,run,revalidate
    P=program;RUN=run;S=revalidate
    assert Path(P.__file__).resolve()==R/MEM/"program.py"
    assert Path(RUN.__file__).resolve()==R/MEM/"run.py"
    assert Path(S.__file__).resolve()==R/STATS/"revalidate.py"
    ctx.prec=448
def rms(v):
    return float(np.linalg.norm(v)/math.sqrt(len(v)))
def cast(x):
    return x if isinstance(x,arb) else P.cv(x)
def midpoint(x):
    return float(x.mid())
def midvec(v):
    return np.asarray([midpoint(x)for x in v])
def radvec(v):
    return np.asarray([float(x.rad())for x in v])
def enclosure(q,r):
    return P.cv(q-r).union(P.cv(q+r))
def qround(y,q):
    with G.context(precision=q,round=G.RoundToNearest):
        return [Q(G.mpfr(x))for x in y]
def jacobian(M,t,y):
    d=M.d;x=tuple(y)+(t,)
    D=np.zeros((d,d+1))
    for i,row in enumerate(M.rows):
        for c,mon in row:
            for k,j in enumerate(mon):
                D[i,j]+=float(c*math.prod(x[v]for a,v in enumerate(mon)if a!=k))
    return D
def jac_series(M,t,V,h,N=16):
    # Coefficients in normalized step variable theta of J(y(t+h theta)).
    d=M.d
    yy=np.array([[midpoint(v[k])*float(h)**k for k in range(N)]for v in V])
    x=np.vstack((yy,np.array([float(t),float(h)]+[0.]*(N-2))))
    D=np.zeros((N,d,d))
    for i,row in enumerate(M.rows):
        for c,mon in row:
            for k,j in enumerate(mon):
                if j>=d:continue
                z=np.array([float(c)])
                for a,v in enumerate(mon):
                    if a!=k:z=np.convolve(z,x[v])[:N]
                D[:len(z),i,j]+=z
    return D
def transition(D,h,N):
    # Taylor recurrence for dU/dtheta=h J(theta) U.
    I=np.eye(D.shape[1]);U=[I]
    for k in range(N):
        U.append(float(h)/(k+1)*sum((D[j]@U[k-j]for j in range(k+1)),np.zeros_like(I)))
    return sum(U)
def fixed_node_rk4(J,a,b,dt):
    d=J[0].shape[0];I=np.eye(d);U=I.copy();h=2*float(dt)
    for j in range(a,b,2):
        k1=J[j]@U;k2=J[j+1]@(U+h*k1/2);k3=J[j+1]@(U+h*k2/2)
        k4=J[j+2]@(U+h*k3);U=U+h*(k1+2*k2+2*k3+k4)/6
    return U
def backward(U):
    b=[np.eye(U[0].shape[0])]
    for A in reversed(U):
        b.append(b[-1]@A)
    return list(reversed(b))
def relative(a,b):
    den=float(np.linalg.norm(a))
    return float(np.linalg.norm(a-b)/den)if den else 0.
def summarize(v):
    if not len(v):return None
    x=np.array(v,float);assert np.all(np.isfinite(x))
    return [len(x),float(np.min(x)),float(np.median(x)),float(np.quantile(x,.9)),float(np.max(x))]
def field_nodes(M,record,ref,H):
    nodes=record["nodes"];n=len(nodes)
    assert n==65
    T=8*H;dt=T/(n-1);assert len(nodes)==65
    tn=[Q(v["time"])for v in nodes]
    yn=[tuple(map(Q,v["state"]))for v in nodes]
    rad=[Q(v["radiusUpper"])for v in nodes]
    assert tn==[j*dt for j in range(n)] and yn[0]==tuple(map(Q,M.m["states"][0])) and rad[0]==0
    assert all(M.guard(y)for y in yn)
    rr=ref["globalReference"]
    assert Q(rr["horizon"])==T
    e=max(abs(a-Q(b))for a,b in zip(yn[-1],rr["endpoint"]))
    assert e<=rad[-1]+Q(rr["certificates"][-1]["radiusUpper"])
    # Frozen true-state nodes; interval jets include their known uncertainty.
    indices=list(range(0,64,4));V={}
    for j in indices:
        y=tuple(enclosure(x,rad[j])for x in yn[j])
        V[j]=M.series(tn[j],y,Q(1),16,cast)
    J=[jacobian(M,t,y)for t,y in zip(tn,yn)]
    # Cross-check the independent direct derivative and coefficient recurrence.
    grids={}
    diffs=collections.defaultdict(list)
    for div in (1,2):
        h=H/div;N=8*div;stride=64//N;ix=list(range(0,64,stride));U=[];U8=[];UR=[]
        for j in ix:
            D=jac_series(M,tn[j],V[j],h)
            assert np.max(np.abs(D[0]-J[j][:,:M.d]))<=2e-13*(1+np.max(abs(D[0])))
            u=transition(D,h,16);u8=transition(D,h,8)
            uR=fixed_node_rk4([z[:,:M.d]for z in J],j,j+stride,dt)
            U.append(u);U8.append(u8);UR.append(uR)
            diffs["transition16v8"].append(relative(u,u8));diffs["transition16vRK4"].append(relative(u,uR))
            # Existing path enclosure gives independent local Taylor comparison
            # at the archived next node (not a new RK trajectory).
            ypred=midvec([sum((v[k]*P.cv(h)**k for k in range(17)),arb(0))for v in V[j]])
            ytrue=np.asarray(list(map(float,yn[j+stride])))
            diffs["stateTaylor16vPath"].append(float(np.max(abs(ypred-ytrue))))
        B=backward(U);B8=backward(U8);BR=backward(UR)
        diffs["full16v8"].append(relative(B[0],B8[0]));diffs["full16vRK4"].append(relative(B[0],BR[0]))
        f0=[];Gs=np.zeros(4)
        for a,j in enumerate(ix):
            Mx=B[a+1];x=np.asarray(list(map(float,yn[j])))
            x1=np.asarray(list(map(float,yn[j+stride])))
            f=midvec([v[1]for v in V[j]]);ft=J[j][:,M.d]
            o=Mx*f[None,:]
            s=Mx@(J[j][:,:M.d]*x[None,:])
            w=(Mx@ft)*float(tn[j])
            z=Mx*x1[None,:]
            Gs+=np.array([np.sum(o*o),np.sum(s*s),np.sum(w*w),np.sum(z*z)])
            f0.append([float(np.linalg.norm(f)),float(np.linalg.norm(s))])
        Gs[:3]*=float(h)**2;Gs/=M.d
        assert Gs[0]>0 and Gs[3]>0
        I={q:B[0]@np.asarray([float(a-b)for a,b in zip(qround(yn[0],q),yn[0])])for q in FORMATS}
        grids[div]=dict(h=h,N=N,ix=ix,B=B,B8=B8,BR=BR,G=Gs,I=I)
    return (tn,yn,V,grids),dict(endpointOverlap=float(e),maxPathRadius=float(max(rad)),refinements={k:summarize(v)for k,v in diffs.items()})
def local_series(M,V,t,table,degree):
    ctx.cap=degree+1
    y=tuple(arb_series([v[0]],prec=degree+1)for v in V)
    z=arb_series([0,1],prec=degree+1)
    return RUN.ball_step(M,table,y,z,P.cv(t))
def evaldiff(A,B,k0,k1,h):
    z=arb(0);hh=P.cv(h);pw={k:hh**k for k in range(k0,k1+1)}
    return [sum(((a[k]-b[k])*pw[k]for k in range(k0,k1+1)),z)for a,b in zip(A,B)]
def transport(grid,values,metrics):
    X=np.array([midvec(values[j])for j in grid["ix"]])
    Y=np.array([radvec(values[j])for j in grid["ix"]])
    B=grid["B"][1:];b8=grid["B8"][1:];br=grid["BR"][1:]
    v=np.einsum("nji,ni->nj",B,X)
    w=np.einsum("nji,ni->nj",np.abs(B),Y)
    e=v.sum(axis=0);bound=w.sum(axis=0)
    size=rms(e);interval=rms(bound)
    metrics["localBallWidths"].extend(rms(y)/rms(x)for x,y in zip(X,Y)if rms(x)>0)
    metrics["propagatedBallWidths"].append(interval/size if size else 0.)
    if size<=interval:
        metrics["unresolved"].append([size,interval])
    e8=np.einsum("nji,ni->nj",b8,X).sum(axis=0)
    er=np.einsum("nji,ni->nj",br,X).sum(axis=0)
    metrics["prediction16v8"].append(relative(e,e8))
    metrics["prediction16vRK4"].append(relative(e,er))
    # Triangle and RMS diagnostics deliberately discard relative signs.
    out={"signed":size,"initialN":grid["N"]*rms(X[0]),"transportNormSum":sum(map(rms,v)),
         "transportRSS":float(np.linalg.norm(v)/math.sqrt(X.shape[1]))}
    assert size<=out["transportNormSum"]*(1+1e-13)+1e-300
    return e,out
def arithmetic(meta,tab,grid,q):
    sc=meta["format"][str(q)];aq,bq=RUN.qt(tab["rounded"][str(q)])
    Ctime=float(sum(b*b for row,b in zip(aq,bq)if sum(row)))
    E=np.array([sc["outEnergy"]+sc["storeEnergy"],sc["stageEnergy"],Ctime,1.])
    Gs=grid["G"];u=2.**(-q);factor=u/math.sqrt(6.)
    vals=E*Gs
    A=factor*math.sqrt(sum(vals))
    A0=factor*math.sqrt(Gs[3]);Ainc=factor*math.sqrt(sum(vals[:3]))
    Ain=factor*math.sqrt(grid["N"])*float(grid["h"])*sc["K0"]
    return dict(Acontext=A,AstoreOnly=A0,AcontextIncrementOnly=Ainc,ArootNRaw=Ain,
                finalStoreVarianceFraction=float(vals[3]/sum(vals)))
def compute_model(m,tables,methods,path,ref,obs,local):
    M=P.Program(m);H=Q(m["h"])
    (tt,yy,V,grids),diag=field_nodes(M,path,ref,H)
    actual={(r["method"],r["div"]):r for r in obs["observations"]}
    assert not obs["failures"] and len(actual)==len(obs["observations"])
    l0={(r["method"],r["div"]):r for r in local["observations"]if r["state"]==0}
    out=[];counts=collections.Counter();metrics=collections.defaultdict(list)
    autonomous=all(j<M.d for row in M.rows for _,mon in row for j in mon)
    fEnd=rms(np.asarray(list(map(float,M.evaluator(Q)(tt[-1],yy[-1])))))
    for k,meta in sorted(methods.items()):
        if k=="HeHuangQD4":
            counts["exactAliasMethodsExcluded"]+=1;continue
        p=meta["order"];n=p+4;tab=tables[k];intended=RUN.bt(tab["intervals"])
        stored={q:RUN.bt(tab["rounded"][str(q)])for q in FORMATS}
        temp={}
        for j,F in V.items():
            A=local_series(M,F,tt[j],intended,n)
            for a,b in zip(A,F):
                assert all((a[i]-b[i]).contains(0)for i in range(1,p+1)),("paid",m["id"],k,j,p)
                counts["paidIntervals"]+=p
            C={q:local_series(M,F,tt[j],stored[q],6)for q in FORMATS}
            temp[j]=(A,C)
        counts["intendedNodeSeries"]+=len(V);counts["storedNodeSeries"]+=len(V)*len(FORMATS)
        for div,grid in grids.items():
            h=grid["h"];D={};vec={}
            for key,n0,n1 in (("T1",p+1,p+1),("T2",p+1,p+2),("T4",p+1,p+4)):
                ds={j:evaldiff(temp[j][0],V[j],n0,n1,h)for j in grid["ix"]}
                vec[key],D[key]=transport(grid,ds,metrics)
                if key in ("T1","T2"):
                    old=l0[k,div]["principal"if key=="T1"else "twoGrade"]
                    new=rms(midvec(ds[0]))
                    if old is not None:
                        metrics["initialTruncationReplayRelative"].append(abs(new/old-1))
                        assert abs(new/old-1)<2e-10
            v=actual[k,div];assert len(v["formats"])==4
            for q in FORMATS:
                C={};cvect={}
                for key,degree in (("C3",3),("C6",6)):
                    ds={j:evaldiff(temp[j][1][q],temp[j][0],1,degree,h)for j in grid["ix"]}
                    cvect[key],C[key]=transport(grid,ds,metrics)
                    if key=="C3":
                        old=l0[k,div]["formats"][str(q)]["signedLeak3"]
                        if old is not None:
                            new=rms(midvec(ds[0]))
                            metrics["initialCoefficientReplayRelative"].append(abs(new/old-1))
                            assert abs(new/old-1)<2e-10
                I=grid["I"][q];i0=rms(I);ar=arithmetic(meta,tab,grid,q)
                a=v["formats"][str(q)]
                E=[v["truncation"],a["coefficient"],a["input"],a["arithmetic"],a["total"]]
                assert all(math.isfinite(x)and x>=0 for x in E)
                if not E[2]:assert not i0
                P0={key+tag[0].upper()+tag[1:]:w for key,z in {**D,**C}.items()for tag,w in z.items()}
                P0.update(ar)
                P0["Iprop"]=i0
                d0=rms(vec["T4"]+cvect["C6"]+I)
                P0["detSigned"]=d0
                P0["detRSS"]=math.hypot(D["T4"]["signed"],C["C6"]["signed"],i0)
                P0["detSigned2g3"]=rms(vec["T2"]+cvect["C3"]+I)
                P0["totalContextRSS"]=math.hypot(P0["detRSS"],ar["Acontext"])
                P0["totalContextSigned"]=math.hypot(d0,ar["Acontext"])
                P0["totalContextSigned2g3"]=math.hypot(P0["detSigned2g3"],ar["Acontext"])
                P0["totalContextSignedStoreOnly"]=math.hypot(d0,ar["AstoreOnly"])
                P0["totalContextRSSObservedA"]=math.hypot(P0["detRSS"],E[3])
                P0["totalContextSignedObservedA"]=math.hypot(d0,E[3])
                P0["totalObservedRSS"]=math.hypot(*E[:4])
                F=meta["format"][str(q)];h0=float(h);u=2.**(-q);N=grid["N"]
                delta=sum(map(Q,tab["rounded"][str(q)][1]))-1
                assert bool(delta)==(F["leadingGrade"]==1)
                endpoint=float(abs(delta)*8*H)*fEnd if autonomous and delta else None
                intr=[N*h0**(p+1)*meta["relativeNorms"]["Linf"],N*u*h0**F["leadingGrade"]*F["leadingMagnitude"],N*u*h0*F["K0"]]
                assert all(x>0 for x in intr)
                P0["totalIntrinsic"]=math.hypot(*intr)
                P0["totalIntrinsicRootN"]=math.hypot(intr[0],intr[1],intr[2]/math.sqrt(N))
                out.append(dict(model=m["id"],domain=m["broad_domain"],subtype=m["subtype"],family=meta["family"],method=k,
                    order=p,div=div,format=q,grade=F["leadingGrade"],autonomousGradeOneEndpoint=endpoint,
                    nonnegativeWeights=all(Q(b)>=0 for b in tab["rounded"][str(q)][1]),exactNearby=meta["exactInputLabel"]=="published-family-member",
                    actual=E,intrinsic=intr,pred=P0))
    # Every successful original row except the deliberate exact alias.
    assert len(out)==(len(actual)-2)*4
    assert len(metrics["unresolved"])==0,("numerically unresolved",m["id"],metrics["unresolved"][:10])
    diag.update(counts=dict(counts),checks={k:summarize(v)for k,v in metrics.items()if k!="unresolved"},
                unresolvedPropagatedVectors=len(metrics["unresolved"]),
                problemGeometry={str(k):v["G"].tolist()for k,v in grids.items()})
    return out,diag

class Weights:
    def __init__(self,keys):
        D={};self.leaf=np.asarray([D.setdefault(k,len(D))for k in keys],int)
        self.T=S.Index(list(D));self.N=len(D)
    def get(self,mask):
        i=np.flatnonzero(mask)
        if not len(i):return i,np.empty(0)
        k=self.leaf[i];n=np.bincount(k,minlength=self.N)
        j,w=self.T.weights(n>0);u=np.zeros(self.N);u[j]=w
        v=u[k]/n[k];assert abs(v.sum()-1)<1e-10
        return i,v
def cellkeys(r):
    return (r["domain"],r["subtype"],r["model"],r["model"],r["order"],(r["family"],r["family"]),"memory-electrodiffusion",r["method"])
class Cells:
    def __init__(self,rows):
        self.rows=rows;self.N=len(rows)
        self.keys=[cellkeys(r)for r in rows];self.W=Weights(self.keys)
        for k in ("domain","family","order","method","format","model"):
            setattr(self,k,np.asarray([r[k]for r in rows]))
        self.actual=np.array([r["actual"]for r in rows])
        self.intrinsic=np.array([r["intrinsic"]for r in rows])
        self.data={k:np.array([r["pred"][k]for r in rows])for k in rows[0]["pred"]}
        self.data.update({f"intrinsic{x}":self.intrinsic[:,i]for i,x in enumerate(("T","C","A"))})
        self.all=np.ones(self.N,bool)
        self.context=collections.defaultdict(list)
        for i,r in enumerate(rows):self.context[(r["model"],r["order"],r["div"],r["format"])].append(i)
        self.logactual=np.log2(self.actual[:,[0,1,3]])
        self.res=self.logactual-np.log2(self.intrinsic)
        self.resContext=self.logactual[:,2]-np.log2(self.data["Acontext"])
    def fit(self,mask):
        i,w=self.W.get(mask);assert len(i)
        pool=w@self.res[i];ac=float(w@self.resContext[i]);o={};fallback=0
        for p in sorted(set(self.order)):
            j,w=self.W.get(mask&(self.order==p))
            if len(j):o[p]=w@self.res[j]
            else:o[p]=pool;fallback+=1
        return pool,np.array([o[p]for p in self.order]),ac,fallback
class Pairs:
    def __init__(self,C):
        self.C=C;I=[];J=[];keys=[]
        for ct,ii in sorted(C.context.items()):
            for i,j in itertools.combinations(ii,2):
                if C.family[i]==C.family[j]:continue
                I.append(i);J.append(j)
                r=C.rows[i];k=cellkeys(r)
                keys.append(k[:5]+(tuple(sorted((C.family[i],C.family[j]))),k[6]))
        self.I=np.array(I,int);self.J=np.array(J,int);self.W=Weights(keys)
        self.domain=C.domain[self.I];self.order=C.order[self.I];self.format=C.format[self.I]
        self.f1=C.family[self.I];self.f2=C.family[self.J]
        self.all=np.ones(len(I),bool)
    def fam(self,f):return (self.f1==f)|(self.f2==f)
    def metric(self,target,values,mask):
        # Rank ties in predictor receive one-half; actual ties omitted.
        A,B=target[self.I],target[self.J]
        ar=np.sign(A-B);a,b=values[self.I],values[self.J]
        assert np.all(np.isfinite(values))and np.min(values)>=0
        # Common positive eligibility across every reported candidate.
        good=mask&(A>0)&(B>0)&np.all(a>0,axis=1)&np.all(b>0,axis=1)
        i,w=self.W.get(good)
        L=None
        if len(i):
            y=np.log2(A[i])-np.log2(B[i]);z=np.log2(a[i])-np.log2(b[i])
            den=float(w@(y*y))
            if den>0:L=(den,w@((y[:,None]-z)**2))
        i1,w=self.W.get(mask&(ar!=0))
        rank=w@((1+ar[i1,None]*np.sign(a[i1]-b[i1]))/2)if len(i1)else None
        return dict(pairs=int(mask.sum()),logPairs=len(i),rankPairs=len(i1),den=L[0]if L else None,sse=L[1]if L else None,rank=rank)
def finish(m,names):
    return {**{k:v for k,v in m.items()if k not in ("sse","rank")},
            "scores":{n:[1-float(m["sse"][j])/m["den"]if m["sse"]is not None else None,
                         float(m["rank"][j])if m["rank"]is not None else None]for j,n in enumerate(names)}}
def folds_summary(rows,names):
    if not rows:return None
    by=collections.defaultdict(list)
    for d,f,v in rows:by[d].append(v)
    L=[[v for v in z if v["den"]is not None]for z in by.values()]
    L=[z for z in L if z]
    K=[[v for v in z if v["rank"]is not None]for z in by.values()]
    K=[z for z in K if z]
    den=float(np.mean([np.mean([v["den"]for v in z])for z in L]))if L else None
    e=np.mean([np.mean([v["sse"]for v in z],axis=0)for z in L],axis=0)if L else None
    rank=np.mean([np.mean([v["rank"]for v in z],axis=0)for z in K],axis=0)if K else None
    return dict(folds=len(rows),domains=len(by),logFolds=sum(map(len,L)),rankFolds=sum(map(len,K)),
                **finish(dict(pairs=sum(v["pairs"]for d,f,v in rows),logPairs=sum(v["logPairs"]for d,f,v in rows),
                         rankPairs=sum(v["rankPairs"]for d,f,v in rows),den=den,sse=e,rank=rank),names))
CHANNELS={
"truncation":(0,("intrinsicT","T1Signed","T2Signed","T4Signed","T4InitialN","T4TransportNormSum","T4TransportRSS")),
"coefficient":(1,("intrinsicC","C3Signed","C6Signed","C6InitialN","C6TransportNormSum","C6TransportRSS")),
"arithmetic":(3,("intrinsicA","ArootNRaw","AcontextIncrementOnly","AstoreOnly","Acontext")),
"total":(4,("totalIntrinsic","totalIntrinsicRootN","totalContextSigned2g3","totalContextRSS","totalContextSigned",
            "totalContextSignedStoreOnly","totalContextRSSObservedA","totalContextSignedObservedA","totalObservedRSS"))}
FIT=("pooledIntrinsic","orderIntrinsic","hybridSignedIntrinsicA","hybridRSSIntrinsicA","hybridSignedCalibratedContextA","hybridRSSCalibratedContextA")
def fitted(C,mask):
    pool,order,gamma,fallback=C.fit(mask)
    X=C.intrinsic
    pooled=X*np.exp2(pool);order0=X*np.exp2(order);AC=C.data["Acontext"]*2**gamma
    return np.column_stack([np.linalg.norm(pooled,axis=1),np.linalg.norm(order0,axis=1),
      np.hypot(C.data["detSigned"],order0[:,2]),np.hypot(C.data["detRSS"],order0[:,2]),
      np.hypot(C.data["detSigned"],AC),np.hypot(C.data["detRSS"],AC)]),fallback,gamma
def analysis(rows):
    C=Cells(rows);P0=Pairs(C);out={}
    for label,(j,names) in CHANNELS.items():
        vals=np.column_stack([C.data[n]for n in names]);target=C.actual[:,j]
        sets={"common":P0.format!=113,"q113":P0.format==113}
        for q in FORMATS:sets[f"q{q}"]=P0.format==q
        if label=="truncation":sets={"common":P0.format==53}
        for p in sorted(set(P0.order)):sets[f"p{p}"]=(P0.order==p)&sets["common"]
        for d in sorted(set(P0.domain)):
            sets["domain:"+str(d)]=sets["common"]&(P0.domain==d)
            sets["withoutDomain:"+str(d)]=sets["common"]&(P0.domain!=d)
        for f in sorted(set(C.family)):
            sets["withoutFamily:"+str(f)]=sets["common"]&~P0.fam(f)
        nn=np.array([r["nonnegativeWeights"]for r in C.rows]);near=np.array([r["exactNearby"]for r in C.rows])
        sets["bothNonnegativeWeights"]=sets["common"]&nn[P0.I]&nn[P0.J]
        sets["externalExcludingNearby"]=sets["common"]&~(near[P0.I]|near[P0.J])
        if label=="total":
            E=C.actual[:,4]
            y=np.abs(np.log2(E[P0.I])-np.log2(E[P0.J]))
            sets["factorTwoCommon"]=sets["common"]&(y>=1)
            d=np.argmax(C.actual[:,:4],axis=1)
            for k,ca in enumerate(("truncation","coefficient","input","arithmetic")):
                sets["dominantBoth:"+ca]=sets["common"]&(d[P0.I]==k)&(d[P0.J]==k)
            sets["notBothArithmeticDominant"]=sets["common"]&~((d[P0.I]==3)&(d[P0.J]==3))
        nom={s:finish(P0.metric(target,vals,m),names)for s,m in sets.items()if np.any(m)}
        out[label]={"fixed":nom,"candidates":list(names)}
        # Same observed subset, equal held-domain & family folds. For the
        # intrinsic calibration and arithmetic scale, use only other held
        # groups and only the corresponding component, never total.
        for qname,qmask in (("common",C.format!=113),("q113",C.format==113)):
            if label=="truncation":
                if qname=="q113":continue
                qmask=C.format==53
            subsets={k:v for k,v in sets.items()if k=="common"or k=="q113"or k.startswith("q")or k in ("bothNonnegativeWeights","externalExcludingNearby")or (label=="total"and (k=="factorTwoCommon"or k.startswith("dominant")or k=="notBothArithmeticDominant"))}
            subs={k:[]for k in subsets};fallback=0;gamma=[];fits=0
            usefit=label=="total"
            for d in sorted(set(C.domain)):
                held=(P0.domain==d)&qmask[P0.I]
                for f in sorted(set(P0.f1[held])|set(P0.f2[held])):
                    test=held&P0.fam(f)
                    if not np.any(test):continue
                    vv=vals
                    if usefit:
                        train=qmask&(C.domain!=d)&(C.family!=f)
                        cal,fall,g=fitted(C,train);vv=np.column_stack([vals,cal])
                        fallback+=fall;gamma.append(g);fits+=1
                    for k,ss in subsets.items():
                        ms=test&ss
                        if np.any(ms):subs[k].append((d,f,P0.metric(target,vv,ms)))
            nn=names+(FIT if usefit else ())
            out[label][f"heldDomainFamily:{qname}"]={k:folds_summary(v,nn)for k,v in subs.items()if v}
            if usefit:
                out[label][f"calibration:{qname}"]={"fits":fits,"orderFallbacks":fallback,"contextArithmeticLog2Scale":summarize(gamma)}
    # Absolute magnitude ratio summaries, independent of comparative ranks.
    for label,(j,names) in CHANNELS.items():
        o={}
        for q in FORMATS:
            if label=="truncation" and q!=53:continue
            y=C.actual[:,j];m=(C.format==q)&(y>0)
            o[str(q)]={}
            for n in names:
                v=C.data[n];j0,w=C.W.get(m&(v>0));assert len(j0)
                z=v[j0]/y[j0];order=np.argsort(z);cw=np.cumsum(w[order])
                med=lambda a:float(z[order[min(np.searchsorted(cw,a),len(cw)-1)]])
                o[str(q)][n]={"count":len(j0),"ratioQ10MedianQ90":[med(.1),med(.5),med(.9)],
                              "weightedMeanAbsLog2":float(w@np.abs(np.log2(z)))}
        out[label]["absoluteRatios"]=o
    # Weight contextual input error ratios only on its nonzero support.
    m=C.actual[:,2]>0;i,w=C.W.get(m);v=C.data["Iprop"][i]/C.actual[i,2]
    assert all(v>0)
    out["input"]={"nonzeroCells":len(i),"ratio":summarize(v),"weightedMeanAbsLog2":float(w@np.abs(np.log2(v))),
        "zeroCells":int(np.sum(C.actual[:,2]==0)),"zeroPredictionsOnZero":int(np.sum((C.actual[:,2]==0)&(C.data["Iprop"]==0)))}
    out["coverage"]={"methodCells":len(rows),"formulations":len(set(C.model)),"families":len(set(C.family)),
                "methods":len(set(C.method)),"pairsAll":len(P0.I),"pairsCommon":int(np.sum(P0.format!=113)),
                "zeroObservedCounts":list(map(int,np.sum(C.actual==0,axis=0))),
                "finalStoreVarianceFraction":summarize(C.data["finalStoreVarianceFraction"])}
    return out
def weighted_ratios(z,w):
    i=np.argsort(z);c=np.cumsum(w[i])
    return [float(z[i[min(np.searchsorted(c,a),len(c)-1)]])for a in (.1,.5,.9)]
def secondary(rows):
    # Same-method refinement, not independent formula-pair or new solve.
    groups=collections.defaultdict(dict)
    for r in rows:
        key=(r["model"],r["method"],r["format"]);assert r["div"] not in groups[key]
        groups[key][r["div"]]=r
    co,fi=zip(*[(v[1],v[2])for _,v in sorted(groups.items())])
    W=Weights([cellkeys(r)for r in co])
    formats=np.asarray([r["format"]for r in co]);order=np.asarray([r["order"]for r in co])
    grade=np.asarray([r["grade"]for r in co]);res={}
    CH={
      "truncation":(0,("asymptoticOrder","T1Signed","T2Signed","T4Signed")),
      "coefficient":(1,("asymptoticLeakageGrade","C3Signed","C6Signed")),
      "initial":(2,("noStepDependence","Iprop")),
      "arithmetic":(3,("rootN","noStepDependence","Acontext","AstoreOnly","AcontextIncrementOnly")),
      "total":(4,("totalIntrinsic","totalIntrinsicRootN","totalContextSigned","totalContextRSS","totalObservedRSS"))}
    for k,(j,ns) in CH.items():
        a=np.asarray([r["actual"][j]for r in co]);b=np.asarray([r["actual"][j]for r in fi])
        def ratio(n):
            if n=="asymptoticOrder":return np.exp2(-order.astype(float))
            if n=="asymptoticLeakageGrade":return np.exp2(1-grade.astype(float))
            if n=="rootN":return np.full(len(a),math.sqrt(2.))
            if n=="noStepDependence":return np.ones(len(a))
            x=np.asarray([r["pred"][n]for r in co]);y=np.asarray([r["pred"][n]for r in fi])
            return np.divide(y,x,out=np.zeros_like(y),where=x>0)
        pred=np.column_stack([ratio(n)for n in ns]);v=np.divide(b,a,out=np.zeros_like(b),where=a>0)
        qout={}
        for q in FORMATS:
            if k=="truncation" and q!=53:continue
            i,w=W.get((formats==q)&(v>0)&np.all(pred>0,axis=1))
            if not len(i):continue
            y=np.log2(v[i]);z=np.log2(pred[i]);den=float(w@(y*y))
            ri,w2=W.get((formats==q)&(a!=b)&(v>0)&np.all(pred>0,axis=1))
            rank=w2@((1+np.sign(v[ri,None]-1)*np.sign(pred[ri]-1))/2) if len(ri)else None
            qout[str(q)]={"cells":len(i),"observedFineOverCoarse":weighted_ratios(v[i],w),
              "scores":{n:{"ratio":weighted_ratios(pred[i,k0],w),"absLog2":float(w@abs(y-z[:,k0])),
                       "skill":1-float(w@((y-z[:,k0])**2))/den if den else None,
                       "refinementDirection":float(rank[k0])if rank is not None else None}for k0,n in enumerate(ns)}}
        res[k]=qout
    # Autonomous consistency defect time-drift control.
    C=Cells(rows);ends=np.array([r["autonomousGradeOneEndpoint"]or 0. for r in rows])
    ratios={}
    for q in FORMATS:
        for div in (1,2):
            m=np.array([r["div"]==div for r in rows])&(C.format==q)&(ends>0)
            i,w=C.W.get(m)
            if not len(i):continue
            obs=C.actual[i,1];assert np.min(obs)>0
            preds={"endpoint":ends[i],"intrinsicC":C.intrinsic[i,1],
                   "signedC3":C.data["C3Signed"][i],"signedC6":C.data["C6Signed"][i]}
            ratios[f"{q}/{div}"]={"cells":len(i),"predictedOverObserved":{n:weighted_ratios(v/obs,w)for n,v in preds.items()},
                "weightedMeanAbsLog2":{n:float(w@np.abs(np.log2(v/obs)))for n,v in preds.items()}}
    # Direction loss, using exactly the no-fit signed propagated predictions.
    d={}
    for base,keys in (("T",("T4Signed","T4TransportNormSum")),("C",("C6Signed","C6TransportNormSum")),("deterministic",("detSigned","detRSS"))):
        vv=C.data[keys[0]]/C.data[keys[1]]
        m=C.format!=113
        if base=="T":m=C.format==53
        i,w=C.W.get(m);j=i[int(np.argmin(vv[i]))];row=rows[j]
        d[base]={"ratio":weighted_ratios(vv[i],w),"minRatio":float(vv[j]),
          "example":{k:row[k]for k in ("model","method","order","div","format","actual")},
          "predictedMagnitudes":[float(C.data[k][j])for k in keys]}
    return {"sameMethodGridRefinement":res,"autonomousConsistencyTimeDrift":ratios,"signedDirectionDiagnostics":d}
def main():
    a=argparse.ArgumentParser();a.add_argument("--repo",required=True,type=Path);a.add_argument("--expected",type=Path)
    a.add_argument("--out",type=Path);a.add_argument("--ids",nargs="+");a.add_argument("--verbose",action="store_true");arg=a.parse_args()
    configure(arg.repo)
    models=read(MEM+"catalog.json");tables={r["id"]:r for r in read(MEM+"format-tables.json.gz")}
    methods={r["id"]:r for r in read(MEM+"methods.json")}
    paths={r["id"]:r for r in read(PATH+"flow-paths.json.gz")};ref={r["id"]:r for r in read(MEM+"references.json.gz")}
    obs={r["id"]:r for r in read(MEM+"global-observations.json.gz")};local={r["id"]:r for r in read(MEM+"local-observations.json.gz")}
    old=read(PATH+"input-hashes.json")
    for k,sha in old["modelSources"].items():source(MEM+k);assert PIN[MEM+k]==sha
    for line in source(PATH+"PREDICTION-FREEZE.sha256").read_text().splitlines():
        sha,k=line.split()
        if k=="flow-paths.json.gz":assert PIN[PATH+k]==sha
    # Exact-method alias checked independently at rational coefficient level.
    assert tables["HeHuangQD4"]["intervals"]==tables["Classical RK4"]["intervals"]
    out=[];diag={};t=time.monotonic()
    for m in models:
        mid=m["id"]
        if arg.ids and mid not in arg.ids:continue
        z,x=compute_model(m,tables,methods,paths[mid],ref[mid],obs[mid],local[mid])
        out.extend(z);diag[mid]=x
        print(mid,"rows",len(z),"seconds",round(time.monotonic()-t,2),"refinement",x["refinements"]["transition16v8"],flush=True)
    if arg.ids:
        print("PARTIAL",json.dumps(diag,sort_keys=True),flush=True);return
    assert len(out)==2040
    result=analysis(out)
    z={"secondary":secondary(out),"scope":"Existing certified memory paths, fixed-grid observed endpoints, no method-trajectory reruns or model counts.",
       "inputSHA256":PIN,"rowsSHA256":hashlib.sha256(canonical(out)).hexdigest(),
       "diagnostics":diag,"analysis":result}
    raw=canonical(z);sha=hashlib.sha256(raw).hexdigest()
    gz=gzip.compress(raw,mtime=0)
    if arg.out:arg.out.write_bytes(gz if arg.out.suffix==".gz"else raw)
    if arg.expected:
        e=json.loads(arg.expected.read_bytes());assert e["inputSHA256"]==PIN and e["rawSHA256"]==sha and e["rowsSHA256"]==z["rowsSHA256"]
        print("EXPECTED PASS",flush=True)
    print("RECEIPT",json.dumps({"rawSHA256":sha,"rawBytes":len(raw),"gzipBytes":len(gz),"rowsSHA256":z["rowsSHA256"],"inputSHA256":PIN},sort_keys=True,separators=(",",":")),flush=True)
    if arg.verbose:print("RESULT",raw.decode().strip(),flush=True)
    else:
        a=result;small={"coverage":a["coverage"],"input":a["input"],"channels":{k:{s:v for s,v in a[k]["fixed"].items()if s in ("common","q113","q11","q24","q53","notBothArithmeticDominant","dominantBoth:arithmetic","factorTwoCommon")}for k in CHANNELS},
              "held":{k:{s:a[k]["heldDomainFamily:common"].get(s)for s in ("common","q11","q24","q53","notBothArithmeticDominant","dominantBoth:arithmetic","factorTwoCommon")if s in a[k]["heldDomainFamily:common"]}for k in CHANNELS}}
        print("SUMMARY",json.dumps(small,sort_keys=True,separators=(",",":")),flush=True)
    return z
if __name__=="__main__":main()
