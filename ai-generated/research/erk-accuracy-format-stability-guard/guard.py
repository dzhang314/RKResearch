#!/usr/bin/env python3
"""Certified stored-table scalar stability guards on archived frozen Jacobians.
No RK trajectory or ODE reference is reevaluated.
"""
import argparse,collections as C,gzip,hashlib,itertools,json,math,runpy,sys,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import gmpy2 as G
from flint import arb,acb,fmpq,fmpq_poly,fmpq_mat,ctx
R=None;J=None;S=None;OLD=None
MEM='erk-accuracy-memory-electrodiffusion-holdout/'
HD='erk-accuracy-high-dimensional-holdout/'
PATH='erk-accuracy-signed-adaptive-cost/'
GLOBAL='erk-accuracy-signed-global-propagation/'
CROSS='erk-accuracy-cross-channel-cancellation/'
TRAJ='erk-accuracy-measures-high-order-trajectory/'
FORMATS=(11,24,53,113)
def configure(repo):
    global R,J,S,OLD
    R=Path(repo).resolve();sys.path.insert(0,str(R/CROSS))
    import joint_total as J
    J.configure(R);S=J.S;S.source(CROSS+'joint_total.py')
    OLD=runpy.run_path(str(S.source(GLOBAL+'storage_stability.py')),run_name='prior_storage_guard')
    ctx.prec=320
def fq(x):
    x=Q(x);return fmpq(x.numerator,x.denominator)
def arbq(x):return arb(fq(x))
def box(x):
    return (Q(x),Q(x))if isinstance(x,str)else tuple(map(Q,x))
def ball(x):
    a,b=x;return arbq(a)if a==b else arbq(a).union(arbq(b))
def bounds(x):
    return [str(x.lower().fmpq()),str(x.upper().fmpq())]
def boxc(z):
    return [bounds(z.real),bounds(z.imag)]
def poly_hash(p):
    return hashlib.sha256(S.canon(list(map(str,p)))).hexdigest()
def rn(v,q):
    with G.context(precision=q,round=G.RoundToNearest):
        z=G.mpq(G.mpfr(G.mpq(v.numerator,v.denominator)))
        return Q(int(z.numerator),int(z.denominator))
def jac(m,t,y):
    d=m['dimension'];x=list(map(Q,y))+[t];assert len(y)==d
    A=[[Q(0)]*d for _ in range(d)]
    for i,row in enumerate(m['monomials']):
        for c,mon in row:
            for j,k in enumerate(mon):
                assert 0<=k<=d
                if k<d:A[i][k]+=Q(c)*math.prod(x[v]for l,v in enumerate(mon)if l!=j)
    return fmpq_mat([[fq(v)for v in r]for r in A])
def rootlist(p):
    d=p.degree();assert d>0
    r=p.complex_roots()
    assert sum(n for _,n in r)==d
    assert not any(x.overlaps(y)for i,(x,n)in enumerate(r)for y,m in r[:i])
    ss=sum((z*n for z,n in r),acb(0))
    tr=-p[d-1]/p[d]
    assert ss.real.lower().fmpq()<=tr<=ss.real.upper().fmpq() and ss.imag.contains(0),(str(tr),str(ss))
    return r
def isreal(roots,i):
    z,n=roots[i]
    j=[j for j,(w,m)in enumerate(roots)if w.overlaps(z.conjugate())]
    assert len(j)==1 and n==roots[j[0]][1]
    return j[0]==i
def root_roles(p,r):
    v=['positive'if z.real>0 else'negative'if z.real<0 else'uncertain'for z,n in r]
    z0=next(i for i,a in enumerate(p)if a)
    s0=[i for i,(z,n)in enumerate(r)if z.contains(acb(0))]
    assert sum(r[i][1]for i in s0)==z0 and len(s0)<=1
    for i in s0:v[i]='zero'
    g0=None
    if 'uncertain'in v:
        # P(i w)=E(-w²)+i w O(-w²). Exact nonzero imaginary
        # eigenvalues are recovered from the negative real roots of gcd(E,O).
        E=fmpq_poly(list(p)[::2]);O=fmpq_poly(list(p)[1::2]);g=E.gcd(O)
        g0={'degree':g.degree(),'sha256':poly_hash(g),'imaginaryRoots':0}
        if g.degree()>0:
            rr=rootlist(g)
            for j,(z,n)in enumerate(rr):
                if not isreal(rr,j):continue
                if z.real<0:
                    w=acb(0,(-z.real).sqrt())
                    for a in (w,-w):
                        ii=[i for i,(b,m)in enumerate(r)if b.overlaps(a)]
                        assert len(ii)==1 and r[ii[0]][1]==n and v[ii[0]]=='uncertain'
                        v[ii[0]]='imaginary';g0['imaginaryRoots']+=n
    out=[]
    for i,((z,n),role)in enumerate(zip(r,v)):
        if role=='zero':z=acb(0)
        elif role=='imaginary':z=acb(0,z.imag)
        elif isreal(r,i):z=acb(z.real,0)
        elif role=='uncertain':pass
        out.append((z,n,role))
    return out,g0
def spectral(m,t,y):
    A=jac(m,t,y);p=A.charpoly();d=m['dimension']
    assert p.degree()==d and p[d]==1 and -p[d-1]==sum(A[i,i]for i in range(d))
    r,g=root_roles(p,rootlist(p))
    assert sum(n for z,n,k in r)==d
    return r,dict(dimension=d,charpolySHA256=poly_hash(p),zeroMultiplicity=next(i for i,x in enumerate(p)if x),
                  roleCounts=dict(Counter_roles(r)),imaginaryGCD=g,roots=[{'box':boxc(z),'multiplicity':n,'role':k}for z,n,k in r])
def Counter_roles(r):
    u=C.Counter()
    for z,n,k in r:u[k]+=n
    return u
def axis_poly(c,kind):
    if kind=='real':
        P=fmpq_poly([fq((-1)**i*v)for i,v in enumerate(c)])
        return P*P-1
    E=fmpq_poly([fq((-1)**i*v)for i,v in enumerate(c[::2])]);O=fmpq_poly([fq((-1)**i*v)for i,v in enumerate(c[1::2])])
    return E*E+fmpq_poly([0,1])*O*O-1
def axis(c,kind):
    p=axis_poly(c,kind);assert p[0]==0
    if p.is_zero():return dict(kind='whole-axis',reach=None,initialSign=0,degree=0)
    n=next(i for i,a in enumerate(p)if a)
    s=1 if p[n]>0 else -1
    rr=rootlist(p)
    roots=[]
    for j,(z,m)in enumerate(rr):
        if not isreal(rr,j):continue
        if z.real>0:roots.append((z.real,m))
        else:assert z.real<0 or z.contains(acb(0))
    roots.sort(key=lambda t:Q(str(t[0].lower().fmpq())))
    assert all(a[0].upper()<b[0].lower()for a,b in zip(roots,roots[1:]))
    first=next((x for x,m in roots if m%2),None)
    # P's highest positive-power coefficient is positive, hence eventually
    # unstable; a negative initial sign guarantees an odd crossing.
    assert p[p.degree()]>0
    if s<0:assert first is not None
    if first is not None and kind=='imag':first=first.sqrt()
    reach=bounds(first)if s<0 else ['0','0']
    return dict(kind='positive'if s<0 else 'zero',initialSign=s,originGrade=n if kind=='real'else 2*n,
                reach=reach,firstStableEntry=bounds(first)if s>0 and first is not None else None,
                polynomialSHA256=poly_hash(p),degree=p.degree(),positiveRealRoots=len(roots),
                positiveOddRoots=sum(m%2 for x,m in roots))
def pair_add(a,b):return a[0]+b[0],a[1]+b[1]
def pair_mul(a,b):
    z=[u*v for u in a for v in b];return min(z),max(z)
def pair_scale(a,k):return pair_mul(a,(Q(k),Q(k)))
def box_poly_origin(c,kind):
    z=(Q(0),Q(0));p={}
    def add(i,x):p[i]=pair_add(p.get(i,z),x)
    if kind=='real':
        for i,a in enumerate(c):
            for j,b in enumerate(c):add(i+j,pair_scale(pair_mul(a,b),(-1)**(i+j)))
    else:
        for i,a in enumerate(c):
            for j,b in enumerate(c):
                if i%2!=j%2:continue
                k=(i+j)//2;sgn=(-1)**(i//2+j//2)
                add(k,pair_scale(pair_mul(a,b),sgn))
    add(0,(Q(-1),Q(-1)));assert p[0]==z
    for i in sorted(p):
        a,b=p[i]
        if a==b==0:continue
        return {'initialSign':1 if a>0 else -1 if b<0 else None,'originGrade':i if kind=='real'else 2*i,
                'coefficient':[str(a),str(b)]}
    return {'initialSign':0,'originGrade':None}
def table_profiles():
    A={};axes={};checks=C.Counter();mnames=set(S.MS)
    TM={S.normalize_name(k):v for k,v in S.FMT.items()if S.normalize_name(k)not in S.EXACT_ALIAS}
    assert set(TM)==mnames
    old=runpy.run_path(str(S.source(TRAJ+'tables.py')),run_name='highdim_exact_source')['load']()
    S.source(TRAJ+'published-tableaux.json')
    for k in sorted(mnames):
        m=TM[k];T=m['intervals']
        # Exact rational interval evaluation and independent archived R-profile overlap.
        c=OLD['chain_coefficients'](T)
        z=[tuple(map(Q,v))for v in S.CND[k]['rawProfiles']['R']]
        n=max(len(z),len(c));z+=[(Q(0),Q(0))]*(n-len(z));c+=[(Q(0),Q(0))]*(n-len(c))
        c=[(max(a[0],b[0]),min(a[1],b[1]))for a,b in zip(c,z)]
        assert all(a<=b for a,b in c)
        L=S.MS[k]['linearOrder'];assert L>=S.MS[k]['order']
        for i in range(L+1):
            a=Q(1,math.factorial(i));assert c[i][0]<=a<=c[i][1]
            c[i]=(a,a) # Previously exact paid chain conditions.
        while len(c)>1 and c[-1]==(0,0):c.pop()
        A[k]={'intended':[ball(a)for a in c]}
        co={};co['intended']={kind:axis([a[0]for a in c],kind)if all(a==b for a,b in c)else box_poly_origin(c,kind)for kind in ('real','imag')}
        if k in old:
            O=old[k]['tab']
            T0=tuple(tuple(map(Q,r))for r in T[0]),tuple(map(Q,T[1]))
            assert T0==(tuple(tuple(map(Q,r))for r in O[0]),tuple(map(Q,O[1])))
            checks['oldRationalTableauIdentity']+=1
        for q in FORMATS:
            U=m['rounded'][str(q)];x,b=U
            for arow,brow in zip(T[0]+[T[1]],x+[b]):
                assert len(arow)==len(brow)
                for v,w in zip(arow,brow):
                    lo,hi=box(v);w=Q(w);assert rn(lo,q)==rn(hi,q)==w,(k,q,v,w)
                    checks['exactSlotRounding']+=1
            r=OLD['chain_coefficients'](U);assert all(a==b for a,b in r)
            l=[a for a,b in r]
            while len(l)>1 and l[-1]==0:l.pop()
            A[k][q]=[arbq(a)for a in l]
            co[str(q)]={kind:axis(l,kind)for kind in ('real','imag')}
        axes[k]=co
    return A,axes,dict(checks)
def eval_R(c,z):
    a=acb(0)
    for v in reversed(c):a=a*z+v
    b=abs(a)
    if b.upper()<=1:return 'S',b
    if b.lower()>1:return 'U',b
    return '?',b
def guard_status(a):
    if a['loss']:return 'loss'
    if a['possibleLoss']:return 'unresolved'
    if a['intendedUnstable']:return 'preexisting'
    if not a['unresolvedStability']:return 'stable'
    return 'no-loss-uncertain-stability'
def guard(rootlist0,h,A,k,qs):
    # For zero eigenvalues, R(0)=1 exactly in all tableaux.
    I=[];out={};witness={}
    for z,n,role in rootlist0:
        if role=='positive':I.append(None);continue
        zi=z*arbq(h)
        v=eval_R(A[k]['intended'],zi)if role!='zero'else('S',arb(1))
        I.append((zi,v))
    for q in qs:
        M=C.Counter(dict(loss=0,possibleLoss=0,intendedUnstable=0,storedUnstable=0,
                         gain=0,unresolvedStability=0,nonpositive=0,uncertainAxis=0,positive=0))
        bmax=0.;imax=0.;lost=[]
        for i,((z,n,role),v)in enumerate(zip(rootlist0,I)):
            if role=='positive':M['positive']+=n;continue
            if role=='uncertain':M['uncertainAxis']+=n
            else:M['nonpositive']+=n
            zi,(a0,a)=v;b0,b=eval_R(A[k][q],zi)if role!='zero'else('S',arb(1))
            bmax=max(bmax,float(b.upper()));imax=max(imax,float(a.upper()))
            if role!='uncertain':
                M['intendedUnstable']+=n*(a0=='U');M['storedUnstable']+=n*(b0=='U')
                M['gain']+=n*(a0=='U'and b0=='S')
                if a0=='S'and b0=='U':
                    M['loss']+=n
                    lost.append({'rootIndex':i,'multiplicity':n,'intendedModulus':bounds(a),'storedModulus':bounds(b)})
                elif a0!='U'and b0!='S':M['possibleLoss']+=n
            elif a0!='U'and b0!='S':M['possibleLoss']+=n
            if a0!='S'or b0!='S':M['unresolvedStability']+=n
        M['evaluatedModes']=M['nonpositive']+M['uncertainAxis']
        out[q]={**dict(M),'status':guard_status(M),'maxIntendedModulusUpper':imax,'maxStoredModulusUpper':bmax}
        if lost:witness[q]=lost
    return out,witness
def aggregate_guard(rs):
    a=C.Counter()
    for v in rs:
        a.update({k:w for k,w in v.items()if isinstance(w,int)})
    return {**dict(a),'status':guard_status(a),'centers':len(rs),
           'maxIntendedModulusUpper':max(v['maxIntendedModulusUpper']for v in rs),
           'maxStoredModulusUpper':max(v['maxStoredModulusUpper']for v in rs)}
def spectra_guards(A,meta,panels):
    mats={m['id']:m for m in S.read(MEM+'catalog.json')+S.read(HD+'catalog.json')}
    P={z['id']:z for z in S.read(PATH+'flow-paths.json.gz')}
    expected=S.read(GLOBAL+'expected.json')
    assert S.PIN[PATH+'flow-paths.json.gz']==expected['inputSHA256'][PATH+'flow-paths.json.gz']
    # Frozen centers are already certified reference nodes; use their exact
    # rational centers only, not an interval assertion on every true point.
    out={};status={};initial={};detail={};witness=[];norms={}
    by=C.defaultdict(set)
    for pn in ('globalH8Common','globalH8Memory113'):
        for (mid,hh,div,q),z in panels[pn].items():
            assert hh==8
            for k in z:by[mid,div].add((k,q))
    for mid in sorted(mats):
        m=mats[mid];H=Q(m['h']);memory=(mid in P)
        if memory:
            nodes=P[mid]['nodes'];assert len(nodes)==65
            assert all(Q(v['time'])==Q(j)*H/8 for j,v in enumerate(nodes))
            yy=[(Q(nodes[j]['time']),tuple(map(Q,nodes[j]['state'])))for j in range(0,64,4)]
            orig=tuple(map(Q,m['states'][0]));assert yy[0]==(0,orig)
        else:orig=tuple(map(Q,m['x0']));yy=[(Q(0),orig)]
        norms[mid]=math.sqrt(float(sum(x*x for x in orig)/len(orig)))
        assert norms[mid]>0
        d0={};rg=C.defaultdict(list)
        for j,(t,y)in enumerate(yy):
            r,z=spectral(m,t,y);n=j*4 if memory else 0;d0[str(n)]={'time':str(t),**z}
            for div in (1,2):
                if memory and n%(8//div):continue
                names=sorted(set(k for k,q in by[mid,div]));qs={k:sorted(q for n,q in by[mid,div]if n==k)for k in names}
                for k in names:
                    x,w=guard(r,H/div,A,k,qs[k])
                    for q,v in x.items():
                        key=(mid,div,q,k);rg[key].append(v)
                        if j==0:initial[key]=v
                    for q,v in w.items():
                        witness.append(dict(model=mid,node=n,divisor=div,format=q,method=k,modes=v))
        for key,v in rg.items():
            div=key[1];assert len(v)==(8*div if memory else 1)
            status[key]=aggregate_guard(v)
        out[mid]=d0;print('SPECTRA',mid,len(d0),flush=True)
    assert set(initial)==set(status)
    return out,status,initial,witness,norms
def stats_axis(axes):
    count=C.defaultdict(C.Counter);detail=C.defaultdict(list)
    for name,z in axes.items():
        i=z['intended']['imag']['initialSign']
        count['intended']['imagStableNearOrigin']+=int(i==-1);count['intended']['imagUnstableNearOrigin']+=int(i==1);count['intended']['imagUnresolved']+=int(i is None)
        for q in FORMATS:
            x=z[str(q)];s=x['imag']['initialSign'];r=x['real']['initialSign']
            d=count[str(q)];d['methods']+=1;d['imagStableNearOrigin']+=int(s==-1);d['imagUnstableNearOrigin']+=int(s==1)
            d['imagZeroReach']+=int(x['imag']['kind']=='zero')
            d['realZeroReach']+=int(x['real']['kind']=='zero')
            d['lossOfPositiveImagReach']+=int(i==-1 and s==1);d['gainOfPositiveImagReach']+=int(i==1 and s==-1)
            if i==-1 and s==1:detail[str(q)+'Loss'].append(name)
            if i==1 and s==-1:detail[str(q)+'Gain'].append(name)
    return dict(count={k:dict(v)for k,v in count.items()},names=dict(detail))
def metric_summary(P,indices,pred,mask,cols,names):
    v=P.metric(indices,pred[:,cols],mask,names)
    return {'pairs':v['pairs'],'logPairs':v['logPairs'],'rankPairs':v['rankPairs'],
            'scores':{n:{'skill':float(1-v['sse'][j]/v['den'])if v['den'] else None,'rank':float(v['rank'][j])if v['rank'] is not None else None}for j,n in enumerate(names)}}
def panel_compare(meta,panel,status,initial,norms,fit=True):
    C0=J.Cells(meta,panel,True);P=J.Pairs(meta,C0)
    key=[(v[0],v[2],v[3],n)for v,n in zip(C0.context,C0.names)]
    g=np.array([status[k]['status']for k in key],object);g0=np.array([initial[k]['status']for k in key],object)
    sc=np.array([norms[k[0]]for k in key])
    i,w=C0.W.get(C0.all)
    assert np.array_equal(i,np.arange(len(key)))
    cell={}
    sels={'all':C0.all,'q11':C0.format==11,'q24':C0.format==24,'q53':C0.format==53,'q113':C0.format==113}
    for n in sorted(set(C0.source)):sels[n]=C0.source==n
    for label,z in sels.items():
        if not np.any(z):continue
        cell[label]={}
        for name,ss in [('pathAvailable',g),('initial',g0)]:
            zidx,zw=C0.W.get(z);x={}
            for tag in sorted(set(ss[z])):
                j,v=C0.W.get(z&(ss==tag));E=C0.V[j]/sc[j,None]
                x[tag]={'cells':len(j),'grossCount':int(np.sum(E[:,4]>1)),'grossWeightedFraction':float(v@(E[:,4]>1)),
                     'weightedFraction':float(zw@(ss[zidx]==tag)),
                     'normalizedCoefficientQuantiles':J.C.qvec(E[:,1],v),
                     'normalizedArithmeticQuantiles':J.C.qvec(E[:,3],v),
                     'normalizedTotalQuantiles':J.C.qvec(E[:,4],v),'maximumNormalizedTotal':float(np.max(E[:,4]))}
            cell[label][name]=x
    # The guard is a contextual classification; all original calibration and
    # fit training folds remain exactly unchanged, regardless of flag or error.
    q0=(g[P.I]=='loss')|(g[P.J]=='loss')
    q1=(g0[P.I]=='loss')|(g0[P.J]=='loss')
    both=(g[P.I]=='stable')&(g[P.J]=='stable')
    none=(~np.isin(g[P.I],('loss','unresolved')))&(~np.isin(g[P.J],('loss','unresolved')))
    sub={'all':P.all,'bothCertifiedStableAvailableCenters':both,'lossEither':q0,
         'initialLossEither':q1,'neitherConfirmedNorPossibleLoss':none,
         'preexistingEither':(g[P.I]=='preexisting')|(g[P.J]=='preexisting'),
         'possibleUnresolvedEither':(g[P.I]=='unresolved')|(g[P.J]=='unresolved')}
    fixed={}
    idx=np.arange(len(P.I));cols=np.arange(7)
    for label,v in sub.items():
        if np.any(v):fixed[label]=metric_summary(P,idx,P.fixed,v,cols,J.FIX[:7])
    fitted={}
    if fit:
        # J.cold computes original training folds from entire unchanged P,
        # then reports metrics over our additional contextual subsets.
        P.subsets=lambda:sub
        for kind in ('domain','source'):
            fitted[kind]=J.cold(P,kind)
    return dict(cells=len(key),pairs=len(P.I),cellGroups=cell,fixed=fixed,heldUnchanged=fitted)
def transitions(panels,status,initial):
    P=panels['globalH8Common'];F=panels['globalH8Memory113'];d={}
    for v in (P,F):
        for (mid,H,div,q),z in v.items():
            for k,w in z.items():d[mid,div,q,k]=w
    records=[]
    for key,w in sorted(d.items()):
        if status[key]['status']!='loss':continue
        mid,div,q,k=key
        for div2,q2 in [(div,x)for x in FORMATS if x>q]+([(2,q)]if div==1 else []):
            u=(mid,div2,q2,k)
            if u not in d:continue
            if status[u]['status']!='stable':continue
            ratios=[float(x/y)if y>0 else None for x,y in zip(w,d[u])]
            records.append({'source':list(key),'recovered':list(u),'totalRatio':ratios[4],'coefficientRatio':ratios[1],'arithmeticRatio':ratios[3],
               'outlierTotal':w[4],'recoveredTotal':d[u][4],'initialStatus':initial[key]['status']})
    return records
def summarize_guards(status,initial):
    x=C.defaultdict(C.Counter);losses=[]
    for key,v in sorted(status.items()):
        st=v['status'];i=initial[key]['status'];mid,div,q,k=key
        for name in ('all','q='+str(q),'model='+mid):
            x[name][st]+=1;x[name]['initial:'+i]+=1;x[name]['modeLossOccurrences']+=v['loss']
        if st=='loss':losses.append({'model':mid,'divisor':div,'format':q,'method':k,'initial':i,**v})
    return dict(count={k:dict(v)for k,v in x.items()},losses=losses)
def main():
    p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--out',type=Path);p.add_argument('--expected',type=Path)
    p.add_argument('--verbose',action='store_true');a=p.parse_args();configure(a.repo)
    A,ax,ch=table_profiles();gax=stats_axis(ax);print('AXES',json.dumps(gax,sort_keys=True,separators=(',',':')),flush=True)
    meta,panels,early,later,coverage=J.G.load()
    spectra,g,g0,w,norms=spectra_guards(A,meta,panels)
    agg=summarize_guards(g,g0)
    common=panel_compare(meta,panels['globalH8Common'],g,g0,norms,True)
    ext=panel_compare(meta,panels['globalH8Memory113'],g,g0,norms,False)
    tr=transitions(panels,g,g0)
    db=[{'model':mid,'divisor':div,'format':q,'method':k,'initial':g0[key],'availableCenters':v}for key,v in sorted(g.items())for mid,div,q,k in [key]]
    result={'scope':'Exact stored-polynomial geometry and certified scalar tests on exact frozen Jacobian centers; no nonlinear path-stability claim or new RK solves.',
            'inputSHA256':S.PIN,'axisChecks':ch,'axisSummary':gax,'axes':ax,'spectra':spectra,'guards':db,'guardSummary':agg,
            'crossingWitnesses':w,'commonGlobal':common,'q113Memory':ext,'wholeCellRecovery':tr,'archiveCoverage':coverage}
    raw=S.canon(result);gz=gzip.compress(raw,mtime=0);rec=dict(rawSHA256=hashlib.sha256(raw).hexdigest(),rawBytes=len(raw),gzipBytes=len(gz),inputSHA256=S.PIN)
    if a.expected:assert json.loads(a.expected.read_bytes())==rec;print('EXPECTED PASS')
    if a.out:a.out.write_bytes(gz if a.out.suffix=='.gz'else raw)
    print('RECEIPT '+json.dumps(rec,sort_keys=True,separators=(',',':')))
    if a.verbose:print('RESULT '+raw.decode().strip())
    else:
        z={k:result[k]for k in ('axisChecks','axisSummary','guardSummary','wholeCellRecovery','archiveCoverage')}
        z['commonGlobal']={k:common[k]for k in ('cells','pairs','cellGroups')}
        z['commonFixed']={k:{'pairs':v['pairs'],'scores':{n:v['scores'][n]for n in ('nominalRSS3','oracleRSS3','oracleRSS4')}}for k,v in common['fixed'].items()}
        z['commonHeld']={k:{a:{'folds':v['folds'],'scores':{n:v['scores'][n]for n in ('nominalRSS3','orderChannelRSS3','jointNNLS3','oracleRSS4')}}for a,v in f['subsets'].items()}for k,f in common['heldUnchanged'].items()}
        z['q113Memory']={k:ext[k]for k in ('cells','pairs','cellGroups')}
        z['illustrations']={k:{q:{l:{m:x[l][m]for m in ('kind','initialSign','reach','firstStableEntry')if m in x[l]}for l in x}for q,x in ax[k].items()}for k in ('RK4','3/8','TanYam7')}
        print('SUMMARY '+json.dumps(z,sort_keys=True,separators=(',',':')))
    return result
if __name__=='__main__':main()
