#!/usr/bin/env python3
"""A posteriori signed arithmetic-error estimate from an actual implicit stage array."""
from pathlib import Path
import sys,json,hashlib,math
from itertools import product,combinations
from collections import Counter,defaultdict
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'rk-accuracy-rotating-monotone-global'))
sys.path.insert(0,str(ROOT/'rk-accuracy-rotating-signed-stage-defect'))
import rotating_global as B
import signed_stage_defect as D
from rotating_global import I,Q,g,P,isum,idot,iv,av,sv,vs,norm,n2
PRED=('native','plus8','plus16','plus32','oracle')
POL=('weighted','reconstruction')
CH=('stage','arithmetic')

def jacblocks(C,D,Y,interval):
    eta=C[4];s=len(D);G=[]
    for i in range(s):
        v=Y[2*i:2*i+2];r=n2(v) if interval else B.dot(v,v)
        G.append([[D[i][k][l]+eta*(r*int(k==l)+2*v[k]*v[l]) for l in range(2)] for k in range(2)])
    return G

def exact_prediction(M,C,Dq,y,Y,nw,nr,h,actual_root,checks):
    U=list(map(I,Y));s=M['n'];eta=C[4]
    R,F,J=B.stages_rhs(M['A'],Dq,U,list(map(I,y)),eta,h,True)
    Z,beta,W=D.linear_action(J,R)
    G=jacblocks(C,Dq,U,True)
    GZ=[iv(G[i],Z[2*i:2*i+2]) for i in range(s)]
    exact_expr={p:B.stage_output(M,Dq,U,y,eta,h,p) for p in POL}
    stage={
        'weighted':[-h*idot(M['b'],[v[k] for v in GZ]) for k in range(2)],
        'reconstruction':[idot(M['ell'],Z[k::2]) for k in range(2)]
    }
    nat={'weighted':list(map(I,nw)),'reconstruction':list(map(I,nr))}
    ar={p:av(sv(nat[p],exact_expr[p]),stage[p]) for p in POL}
    r2=isum(M['b'][i]*n2(R[2*i:2*i+2]) for i in range(s))
    if actual_root is not None:
        # Exact nonlinear remainder about the *actual approximate* stage array.
        e=sv(U,actual_root);eZ=sv(e,Z);Rem=[];V=[]
        for i in range(s):
            x=U[2*i:2*i+2];u=e[2*i:2*i+2];w=eZ[2*i:2*i+2]
            r=n2(u);cross=2*idot(x,u);rr=[eta*(cross*u[k]+r*x[k]-r*u[k]) for k in range(2)]
            Rem.extend(rr);V.extend(sv(iv(G[i],w),rr))
        AR=[h*idot(M['A'][i],Rem[k::2]) for i in range(s) for k in range(2)]
        assert all(x.l<=0<=x.u for x in sv(iv(J,eZ),AR))
        AV=[h*idot(M['A'][i],V[k::2]) for i in range(s) for k in range(2)]
        GAV=[]
        for i in range(s):GAV.extend(iv(G[i],AV[2*i:2*i+2]))
        assert all(x.l<=0<=x.u for x in av(av(V,GAV),Rem))
        checks['nonlinear_remainder']+=1
    return stage,ar,exact_expr,r2.root(),Z

def practical_prediction(M,C,tv,h,y,Y,nw,nr,bits):
    n=M['n'];eta=C[4]
    with g.context(precision=bits,round=g.RoundToNearest):
        F=g.mpfr;hh=F(h);tt=F(tv);Y=list(map(F,Y));yy=list(map(F,y))
        A=[list(map(F,r)) for r in M['Araw']];b=list(map(F,M['braw']));c=list(map(F,M['craw']))
        Dq=[B.native_damping(C,tt+hh*u) for u in c]
        R,K,J=B.stages_rhs(A,Dq,Y,yy,F(eta),hh)
        Z=B.solve(J,R)
        G=jacblocks(C,Dq,Y,False)
        GZ=[B.mv(G[i],Z[i*2:i*2+2]) for i in range(n)]
        weighted=[yy[k]-hh*B.dot(b,[v[k] for v in K]) for k in range(2)]
        ew=[-hh*B.dot(b,[v[k] for v in GZ]) for k in range(2)]
        # Same stored ell^T A=b^T, evaluated at the chosen diagnostic precision.
        if M['kind']=='gauss':
            el=list(map(F,M['ellraw']));a=F(1)-sum(el)
            rec=[a*yy[k]+B.dot(el,Y[k::2]) for k in range(2)]
            er=[B.dot(el,Z[k::2]) for k in range(2)]
        else:rec=Y[-2:];er=Z[-2:]
        stage={'weighted':ew,'reconstruction':er}
        nat={'weighted':list(map(F,nw)),'reconstruction':list(map(F,nr))}
        exact_expr={'weighted':weighted,'reconstruction':rec}
        ar={p:[(nat[p][k]-exact_expr[p][k])+stage[p][k] for k in range(2)] for p in POL}
        if not all(g.is_finite(x) for l in list(stage.values())+list(ar.values()) for x in l):
            raise ArithmeticError('nonfinite residual predictor')
        return {p:[I(Q(x)) for x in v] for p,v in stage.items()},{p:[I(Q(x)) for x in v] for p,v in ar.items()}

def rel(approx,truth):
    d=norm(truth)
    return None if d.l<=0 else float(norm(sv(approx,truth)).mid()/d.mid())
def relflags(approx,truth):
    d=norm(truth);n=norm(sv(approx,truth))
    return dict(relative=None if d.l<=0 else float(n.mid()/d.mid()),
                cert1pct=bool(d.l>0 and 100*n.u<=d.l),cert10pct=bool(d.l>0 and 10*n.u<=d.l))

def record(A,M,C,h,q):
    y=B.Y0[:];tv=Q(0);eta=C[4];Dq,key=B.get_damping(M,C,tv,h,q)
    if eta:truth,Y0,_,_,_=B.certify(M,Dq,y,eta,h)
    else:truth,_=B.local_linear(M,Dq,h,key,y);Y0=None
    _,Y,status,it,nw,nr=B.native_step(M,C,tv,h,y,q,'weighted')
    checks=Counter();stage,arith,expr,rnorm,Z=exact_prediction(M,C,Dq,y,Y,nw,nr,h,Y0,checks)
    truthvec={p:{'stage':sv(expr[p],truth),'arithmetic':sv(list(map(I,nw if p=='weighted' else nr)),truth)} for p in POL}
    # Exact linear residual correction changes true and predicted output by the same ell*r.
    for ch,P0 in [('stage',stage),('arithmetic',arith)]:
        rw=sv(truthvec['weighted'][ch],P0['weighted']);rr=sv(truthvec['reconstruction'][ch],P0['reconstruction'])
        assert all(a.overlap(b) for a,b in zip(rw,rr));checks['same_signed_remainder']+=1
    if not eta:
        for p in POL:
            assert all(a.overlap(b) for a,b in zip(stage[p],truthvec[p]['stage']))
            assert all(a.overlap(b) for a,b in zip(arith[p],truthvec[p]['arithmetic']))
            checks['exact_linear_predictor']+=2
    predictors={'oracle':{'stage':stage,'arithmetic':arith}}
    errors=[]
    for k,extra in zip(PRED[:4],(0,8,16,32)):
        try:
            a,b=practical_prediction(M,C,tv,h,y,Y,nw,nr,q+extra)
            predictors[k]={'stage':a,'arithmetic':b}
        except (ArithmeticError,ZeroDivisionError,OverflowError) as e:errors.append([k,str(e)])
    res=[]
    for p in POL:
        a=dict(method=A['name'],N=A['N'],p=A['p'],kind=A['kind'],base=C[0],eta=eta,h=str(h),q=q,policy=p,
               stop=status,iterations=it,residual_norm=float(rnorm.mid()),residual_box=B.box(rnorm),targets={},failures=errors)
        for c in CH:
            t=truthvec[p][c]
            a['targets'][c]=dict(norm=B.magnitude(t),box=B.box(norm(t)),predictions={k:dict(norm=B.magnitude(v[c][p]),box=B.box(norm(v[c][p])),**relflags(v[c][p],t)) for k,v in predictors.items()})
        res.append(a)
    checks['actual_stage_arrays']+=1
    return res,checks

def safe_stats(x):return B.qstats(v for v in x if v is not None)
def summarize(rows,checks,fails):
    groups=defaultdict(list)
    for r in rows:groups[(r['N'],r['base'],r['eta'],r['h'],r['q'],r['policy'])].append(r)
    ranks=defaultdict(Counter)
    for _,ls in groups.items():
        for a,b in combinations(ls,2):
            for ch in CH:
                aa,bb=a['targets'][ch],b['targets'][ch];t=B.cm_box(aa['box'],bb['box'])
                if t not in ('smaller','larger'):continue
                for p in PRED+('residual_norm',):
                    if p=='residual_norm':x,y=a['residual_box'],b['residual_box']
                    else:
                        if p not in aa['predictions'] or p not in bb['predictions']:continue
                        x,y=aa['predictions'][p]['box'],bb['predictions'][p]['box']
                    z=B.cm_box(x,y)
                    for stratum in ('all','eta'+str(a['eta']),a['base'],'q'+str(a['q']),a['policy'])+(('same-order',) if a['p']==b['p'] else ()):
                        ranks[('/'.join((ch,stratum,p)))][('concordant' if z==t else 'unresolved' if z=='unresolved' else 'discordant')]+=1
    strata={}
    subsets=[('all',rows),('linear',[r for r in rows if r['eta']==0]),('nonlinear',[r for r in rows if r['eta']])]
    for q in (11,24,53,113):subsets.append(('q'+str(q),[r for r in rows if r['q']==q]))
    for p in POL:subsets.append((p,[r for r in rows if r['policy']==p]))
    for n,*_ in B.BASES:
        subsets.append((n,[r for r in rows if r['base']==n]))
        subsets.append((n+'-nonlinear',[r for r in rows if r['base']==n and r['eta']]))
    for name,rs in subsets:
        strata[name]={}
        for ch in CH:
            D={}
            for p in PRED:
                obs=[r['targets'][ch]['predictions'][p] for r in rs if p in r['targets'][ch]['predictions']]
                rels=[z['relative'] for z in obs]
                D[p]=dict(relative=safe_stats(rels),unresolved_denominator=sum(v is None for v in rels),failed=len(rs)-len(rels),
                          certified_1pct=sum(z['cert1pct'] for z in obs),certified_10pct=sum(z['cert10pct'] for z in obs))
            strata[name][ch]=D
    return dict(records=len(rows),stage_arrays=checks['actual_stage_arrays'],checks=dict(checks),failures=fails,
                predictor_failures=Counter(x[0] for r in rows for x in r['failures']),
                ranks={k:dict(v) for k,v in ranks.items()},strata=strata)

def main():
    mode=sys.argv[1] if len(sys.argv)>1 else 'full'
    bases=B.BASES if mode=='full' else B.BASES[:1]
    Ns=(2,4,6) if mode=='full' else (2,)
    qs=(11,24,53,113);hs=(Q(1,8),Q(1,32))
    rows=[];checks=Counter();fails=[]
    for N,k in product(Ns,('gauss','lobatto','radau')):
        A=B.tableaux(N,k)
        for q in qs:
            M=B.store_method(A,q)
            for base,eta,h in product(bases,(0,4),hs):
                try:r,c=record(A,M,base+(eta,),h,q);rows+=r;checks.update(c)
                except (ArithmeticError,ZeroDivisionError,OverflowError,ValueError) as e:fails.append(dict(method=A['name'],q=q,base=base[0],eta=eta,h=str(h),error=str(e)))
        print('PROGRESS',A['name'],len(rows),len(fails),file=sys.stderr,flush=True)
    raw=json.dumps(dict(records=rows,failures=fails),sort_keys=True,separators=(',',':'),allow_nan=False)+'\n'
    out=summarize(rows,checks,fails);out['detail_sha256']=hashlib.sha256(raw.encode()).hexdigest()
    print(json.dumps(out,sort_keys=True,separators=(',',':'),allow_nan=False))
if __name__=='__main__':main()
