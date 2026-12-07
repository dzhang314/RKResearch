#!/usr/bin/env python3
"""Stored-map tangent propagation of realized native implicit RK arithmetic.

Target: separately advanced certified exact stored-coefficient trajectory.
Practical predictors use only native states/stages and stored coefficients;
no exact flow, exact stage root, or true trajectory enters their arithmetic.
"""
from pathlib import Path
import sys,json,hashlib,math
from collections import Counter,defaultdict
from itertools import product,combinations
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'rk-accuracy-rotating-monotone-global'))
import rotating_global as B
from rotating_global import I,Q,g,P,SCALE,isum,idot,iv,im,tr,av,sv,vs,norm,n2
PRACTICAL=('native','plus8','plus16','plus32')
COMBINED=tuple('combined_'+p for p in PRACTICAL)
ORACLE=('oracle_stage','actual_local_native_tangent','actual_local_root_tangent')
PRED=PRACTICAL+COMBINED+ORACLE
POL=('weighted','reconstruction')

def Gblocks(C,D,U,interval=True):
    eta=C[4];s=len(D);out=[]
    for i in range(s):
        x=U[2*i:2*i+2];rr=n2(x) if interval else B.dot(x,x)
        out.append([[D[i][k][l]+eta*(rr*int(k==l)+2*x[k]*x[l]) for l in range(2)] for k in range(2)])
    return out

def inrhs(s):
    return [[I(int(i%2==k)) for k in range(2)] for i in range(2*s)]

def interval_action(L,J,V):
    """Enclose J^-1 V, including interval preconditioned RHS columns."""
    beta=B.invdef(L,J)
    if beta>=Q(1,2):raise ArithmeticError('interval inverse action failed')
    Z=[]
    for w in tr(V):
        x=iv(L,w);rho=beta/(1-beta)*max(v.upper() for v in x)
        Z.append([v+I(-rho,rho) for v in x])
    return tr(Z),beta

def input_tube(M,D,eta,h,ybox,seed,targets=None):
    """Uniform local fixed-point ball for every exact input in ybox."""
    U,L=seed
    R,_,J=B.stages_rhs(M['A'],D,U,ybox,eta,h,True)
    alpha=max(v.upper() for v in iv(L,R))
    rho=4*max(alpha,Q(1,SCALE))
    if targets:
        rho=max(rho,4*max((a-b).upper() for target in targets for a,b in zip(U,target)))
    beta=B.invdef(L,J)+B.infnorm(L)*h*B.infnorm(M['A'])*eta*(12*max(v.upper() for v in U)*rho+6*rho*rho)
    if not (beta<Q(1,2) and alpha+beta*rho<=rho):return None
    YY=[v+I(-rho,rho) for v in U]
    if targets:
        assert all(a.l<=b.l<=b.u<=a.u for v in targets for a,b in zip(YY,v))
    return YY,rho,beta

def tangent_from_action(M,G,X,h,interval=True):
    n=M['n'];dd=idot if interval else B.dot;mv=iv if interval else B.mv
    BB=M['b'] if interval else M['braw']
    if not interval:
        BB=list(map(g.mpfr,BB))
    # GX is a 2s x 2 block column.
    GX=[]
    for i in range(n):
        GX.extend([ [dd(G[i][k],[X[2*i+l][j] for l in range(2)]) for j in range(2)] for k in range(2)])
    T=[[int(k==j)-h*dd(BB,[GX[2*i+k][j] for i in range(n)]) for j in range(2)] for k in range(2)]
    if interval:
        el=M['ell'];a=1-isum(el)
        Tr=[[a*int(k==j)+idot(el,[X[2*i+k][j] for i in range(n)]) for j in range(2)] for k in range(2)]
        T=[[x.intersect(y) for x,y in zip(r,s)] for r,s in zip(T,Tr)]
    else:
        if M['kind']=='gauss':
            el=list(map(g.mpfr,M['ellraw']));a=g.mpfr(1)-sum(el)
            Tr=[[a*int(k==j)+B.dot(el,[X[2*i+k][j] for i in range(n)]) for j in range(2)] for k in range(2)]
        else:Tr=[list(v) for v in X[-2:]]
        return T,Tr,GX
    return T,GX

def exact_tangent(M,C,D,U,h,ybox,L,checks):
    R,F,J=B.stages_rhs(M['A'],D,U,ybox,C[4],h,True)
    X,beta=interval_action(L,J,inrhs(M['n']))
    G=Gblocks(C,D,U,True);T,GX=tangent_from_action(M,G,X,h,True)
    checks['exact_tangent_action']+=1
    return T,X,G,GX,beta

def reference_nonlinear(M,C,D,ybox,h,native_y,native_cert,checks):
    """Propagate exact branch with interval inputs and derivative mean-value bound."""
    eta=C[4];yc=[B.rq(v) for v in ybox]
    center=native_cert if yc==native_y else B.certify(M,D,yc,eta,h)
    out0,Y0,r0,b0,seed=center
    tube=input_tube(M,D,eta,h,ybox,seed,[Y0])
    if tube is None:raise ArithmeticError('reference input tube failed')
    YY,rho,beta=tube
    T,X,G,GX,betaj=exact_tangent(M,C,D,YY,h,ybox,seed[1],checks)
    delta=[a-I(v) for a,v in zip(ybox,yc)]
    out=av(out0,iv(T,delta))
    naive=B.stage_output(M,D,YY,ybox,eta,h,'weighted')
    out=[a.intersect(b) for a,b in zip(out,naive)]
    if M['kind']!='gauss':out=[a.intersect(b) for a,b in zip(out,YY[-2:])]
    checks['reference_input_tube']+=1
    return out,yc,center,YY,rho,max(beta,betaj)

def connect_inputs(M,D,eta,h,x0,C0,x1,C1,checks,depth=0):
    # Each adjacent certified center branch is connected by a uniform contraction
    # over the input segment; midpoint roots subdivide difficult large segments.
    if x0==x1 and all(a.l==b.l and a.u==b.u for a,b in zip(C0[1],C1[1])):
        checks['input_branch_identical']+=1;return True,depth
    hull=B.array_hull(list(map(I,x0)),list(map(I,x1)))
    for s in (C0[4],C1[4]):
        z=input_tube(M,D,eta,h,hull,s,[C0[1],C1[1]])
        if z is not None:
            checks['input_branch_segment']+=1;return True,depth
    if depth>=8:return False,depth
    x=[(a+b)/2 for a,b in zip(x0,x1)]
    try:C=B.certify(M,D,x,eta,h)
    except ArithmeticError:return False,depth
    checks['input_branch_subdivision']+=1
    a,da=connect_inputs(M,D,eta,h,x0,C0,x,C,checks,depth+1)
    if not a:return False,da
    b,db=connect_inputs(M,D,eta,h,x,C,x1,C1,checks,depth+1)
    return b,max(da,db)

def check_tangent_difference(M,C,h,Gu,Gxu,Gr,Xr,Gxr,Tu,Tr,checks):
    # Shifted-resolvent identity: (I+h G_U A)(G_U X_U-G_* X_*)=(G_U-G_*)X_*.
    s=M['n'];D=[[a-b for a,b in zip(r,t)] for r,t in zip(Gxu,Gxr)]
    AD=[[h*idot(M['A'][i],[D[2*j+k][l] for j in range(s)]) for l in range(2)] for i in range(s) for k in range(2)]
    GD=[]
    for i in range(s):
        GD.extend([[idot(Gu[i][k],[AD[2*i+j][l] for j in range(2)]) for l in range(2)] for k in range(2)])
    rhs=[]
    for i in range(s):
        rhs.extend([[idot([Gu[i][k][j]-Gr[i][k][j] for j in range(2)],
                          [Xr[2*i+j][l] for j in range(2)]) for l in range(2)] for k in range(2)])
    assert all(a.l<=0<=a.u for r,t,u in zip(D,GD,rhs) for a in (x+y-z for x,y,z in zip(r,t,u)))
    Dt=[[-h*idot(M['b'],[D[2*i+k][j] for i in range(s)]) for j in range(2)] for k in range(2)]
    assert all(a.overlap(b-c) for r,t,u in zip(Dt,Tu,Tr) for a,b,c in zip(r,t,u))
    checks['shifted_tangent_identity']+=1

def exact_native_predict(M,C,D,y,Y,y1,h,policy,root_cert,checks):
    """Oracle exact residual and tangent at U; also tangent at exact stored root."""
    U=list(map(I,Y));n=M['n'];eta=C[4];yI=list(map(I,y))
    R,F,J=B.stages_rhs(M['A'],D,U,yI,eta,h,True)
    with g.context(precision=P):
        L=B.center_inverse(B.midmatrix(J))
    columns=[[r,I(int(i%2==0)),I(int(i%2==1))] for i,r in enumerate(R)]
    W,beta=interval_action(L,J,columns)
    Z=[r[0] for r in W];X=[r[1:] for r in W];G=Gblocks(C,D,U,True)
    Tu,GX=tangent_from_action(M,G,X,h,True)
    GZ=[iv(G[i],Z[2*i:2*i+2]) for i in range(n)]
    if policy=='weighted':e=[-h*idot(M['b'],[v[k] for v in GZ]) for k in range(2)]
    else:e=[idot(M['ell'],Z[k::2]) for k in range(2)]
    expr=B.stage_output(M,D,U,y,eta,h,policy)
    d=av(sv(list(map(I,y1)),expr),e)
    if eta:
        _,YR,_,_,seed=root_cert
        Tr,Xr,Gr,Gxr,_=exact_tangent(M,C,D,YR,h,yI,seed[1],checks)
        check_tangent_difference(M,C,h,G,GX,Gr,Xr,Gxr,Tu,Tr,checks)
    else:Tr=Tu
    return d,Tu,Tr,beta

def practical(M,C,tv,h,y,Y,y1,policy,bits,E,verify_single=False):
    """Compare tangent plus local estimator with a fused one-RHS Newton estimator.

    A shared elimination is used ONLY to reduce experiment cost. Elimination
    pivots and each column's rounded arithmetic are independent of the other RHS
    columns. The last column is precisely the standalone single-RHS solve.
    """
    n=M['n'];eta=C[4]
    with g.context(precision=bits,round=g.RoundToNearest):
        F=g.mpfr;hh=F(h);tt=F(tv);U=list(map(F,Y));yy=list(map(F,y));nout=list(map(F,y1));ee=list(map(F,E))
        assert list(map(Q,U))==Y and list(map(Q,yy))==y and list(map(Q,nout))==y1 and list(map(Q,ee))==list(map(Q,E))
        A=[list(map(F,r)) for r in M['Araw']];b=list(map(F,M['braw']));c=list(map(F,M['craw']))
        D=[B.native_damping(C,tt+hh*u) for u in c]
        R,K,J=B.stages_rhs(A,D,U,yy,F(eta),hh)
        rhs=[r+ee[i%2] for i,r in enumerate(R)]
        W=B.solve_multi(J,[[r,int(i%2==0),int(i%2==1),rhs[i]] for i,r in enumerate(R)])
        Z=[r[0] for r in W];X=[r[1:3] for r in W];Fused=[r[3] for r in W]
        if verify_single:assert Fused==B.solve(J,rhs)
        G=Gblocks(C,D,U,False)
        Tw,Tr,GX=tangent_from_action(M,G,X,hh,False)
        if policy=='weighted':
            o=[yy[k]-hh*B.dot(b,[v[k] for v in K]) for k in range(2)]
            GZ=[B.mv(G[i],Z[2*i:2*i+2]) for i in range(n)]
            GF=[B.mv(G[i],Fused[2*i:2*i+2]) for i in range(n)]
            e=[-hh*B.dot(b,[v[k] for v in GZ]) for k in range(2)]
            ef=[-hh*B.dot(b,[v[k] for v in GF]) for k in range(2)]
            acc=ee;T=Tw
        elif M['kind']=='gauss':
            el=list(map(F,M['ellraw']));alpha=F(1)-sum(el)
            o=[alpha*yy[k]+B.dot(el,U[k::2]) for k in range(2)]
            e=[B.dot(el,Z[k::2]) for k in range(2)]
            ef=[B.dot(el,Fused[k::2]) for k in range(2)]
            acc=[alpha*v for v in ee];T=Tr
        else:
            o=U[-2:];e=Z[-2:];ef=Fused[-2:];T=Tr;acc=[F(0),F(0)]
        d=[(nout[k]-o[k])+e[k] for k in range(2)]
        fused=[(acc[k]+(nout[k]-o[k]))+ef[k] for k in range(2)]
        assert all(g.is_finite(x) for x in d+sum(T,[])+fused)
        return d,T,fused

def relflags(v,t):
    a,b=norm(sv(v,t)),norm(t)
    return dict(relative=None if b.l<=0 else float(a.mid()/b.mid()),
                cert1pct=bool(b.l>0 and 100*a.u<=b.l),cert10pct=bool(b.l>0 and 10*a.u<=b.l))

def stat(xs):return B.qstats(x for x in xs if x is not None)
def vmag(x):return B.magnitude(x)
def power_width(x):return max(v.width() for v in x)
def trajectory(A,M,C,nstep,q,policy):
    H=Q(1,2);h=H/nstep;eta=C[4];y=B.Y0[:];yref=list(map(I,y))
    pred={k:[g.mpfr(0),g.mpfr(0)] for k in PRACTICAL+COMBINED}
    oo={k:[I(0),I(0)] for k in ORACLE}
    unsigned={k:I(0) for k in PRACTICAL+ORACLE+('actual_local',)}
    exactflow=[I(0),I(0)]
    checks=Counter();stops=Counter();fail=Counter();branchfail=0;maxdepth=0
    max_ref_width=Q(0);max_ref_beta=Q(0);max_tube_rho=Q(0);max_oracle_beta=Q(0)
    max_tangent_norm=Q(0);max_ref_tangent_norm=Q(0)
    for j in range(nstep):
        tv=j*h;t1=tv+h;D,key=B.get_damping(M,C,tv,h,q)
        if eta:
            root=B.certify(M,D,y,eta,h);local=root[0]
            nextref,yc,cent,tube,rho,beta=reference_nonlinear(M,C,D,yref,h,y,root,checks)
            max_ref_beta=max(max_ref_beta,beta);max_tube_rho=max(max_tube_rho,rho)
            # First try a common input hull including exact reference uncertainty.
            hull=B.array_hull(list(map(I,y)),yref)
            connected=False
            for seed in (root[4],cent[4]):
                z=input_tube(M,D,eta,h,hull,seed,[root[1],tube])
                if z is not None:
                    connected=True;checks['input_branch_full_hull']+=1;break
            if not connected:
                connected,depth=connect_inputs(M,D,eta,h,y,root,yc,cent,checks)
                maxdepth=max(maxdepth,depth)
                if connected:checks['input_branch_via_center']+=1
            if not connected:branchfail+=1
        else:
            root=None
            if key not in B.LCACHE:B.LCACHE[key]=B.certify_linear(M,D,h)
            W,beta=B.LCACHE[key];local=iv(W,list(map(I,y)));nextref=iv(W,yref);max_ref_beta=max(max_ref_beta,beta)
        y1,Y,st,it,nw,nr=B.native_step(M,C,tv,h,y,q,policy)
        actual_local=sv(list(map(I,y1)),local)
        d,Tu,Tr,bb=exact_native_predict(M,C,D,y,Y,y1,h,policy,root,checks)
        max_oracle_beta=max(max_oracle_beta,bb);max_tangent_norm=max(max_tangent_norm,B.infnorm(Tu));max_ref_tangent_norm=max(max_ref_tangent_norm,B.infnorm(Tr))
        mpairs={
            'oracle_stage':(d,Tu),
            'actual_local_native_tangent':(actual_local,Tu),
            'actual_local_root_tangent':(actual_local,Tr)
        }
        for k,(dd,T) in mpairs.items():
            oo[k]=av(iv(T,oo[k]),dd);unsigned[k]=unsigned[k]+norm(dd)
        unsigned['actual_local']=unsigned['actual_local']+norm(actual_local)
        for k,kk,extra in zip(PRACTICAL,COMBINED,(0,8,16,32)):
            if fail[k] or fail[kk]:continue
            try:
                dd,T,fused=practical(M,C,tv,h,y,Y,y1,policy,q+extra,pred[kk],j==0)
                if j==0:checks['standalone_fused_column']+=1
                with g.context(precision=q+extra,round=g.RoundToNearest):
                    pred[k]=av(B.mv(T,pred[k]),dd);pred[kk]=fused
                unsigned[k]=unsigned[k]+norm([I(Q(x)) for x in dd])
            except (ArithmeticError,OverflowError,ZeroDivisionError) as ex:
                fail[k]+=1;fail[kk]+=1
        if not eta:
            assert all(a.overlap(b) for a,b in zip(d,actual_local))
            assert all(a.overlap(b) for r,v in zip(Tu,W) for a,b in zip(r,v))
            actual_now=sv(list(map(I,y1)),nextref)
            for k,x in oo.items():assert all(a.overlap(b) for a,b in zip(x,actual_now))
            checks['exact_linear_tangent']+=1;checks['exact_linear_cumulative']+=3
        # Existing exact-flow pathwise channel is used only as comparison of target definitions.
        ef=B.flow(C,t1,H,local);en=B.flow(C,t1,H,list(map(I,y1)))
        exactflow=av(exactflow,sv(en,ef))
        y=y1;yref=nextref;stops[st]+=1;stops['iterations']+=it;max_ref_width=max(max_ref_width,power_width(yref))
    actual=sv(list(map(I,y)),yref);fn=norm(exactflow);an=norm(actual)
    fr=None if fn.l<=0 else float(an.mid()/fn.mid())
    vals={**oo,**{k:[I(Q(x)) for x in v] for k,v in pred.items() if not fail[k]}}
    result=dict(method=A['name'],N=A['N'],p=A['p'],base=C[0],eta=eta,steps=nstep,q=q,policy=policy,
                actual_global=vmag(actual),actual_box=B.box(an),true_flow_channel=vmag(exactflow),true_flow_box=B.box(fn),
                stored_over_flow=fr,output_native=list(map(str,y)),branch_failures=branchfail,max_branch_depth=maxdepth,
                max_reference_width=float(max_ref_width),max_reference_beta=float(max_ref_beta),max_tube_radius=float(max_tube_rho),
                max_oracle_beta=float(max_oracle_beta),max_tangent_norm=float(max_tangent_norm),max_exact_root_tangent_norm=float(max_ref_tangent_norm),
                stops=dict(stops),checks=dict(checks),failures={k:v for k,v in fail.items() if v},
                predictions={k:dict(norm=vmag(v),box=B.box(norm(v)),**relflags(v,actual),**(dict(unsigned_box=B.box(unsigned[k]),unsigned=float(unsigned[k].mid())) if k in unsigned else {})) for k,v in vals.items()},
                actual_local_unsigned_box=B.box(unsigned['actual_local']))
    return result

def summary(rows,failures,plans):
    checks=Counter();stops=Counter();predfails=Counter();branches=Counter()
    for r in rows:
        checks.update(r['checks']);stops.update(r['stops']);predfails.update(r['failures'])
        branches['uncertified_steps']+=r['branch_failures'];branches['uncertified_paths']+=int(r['branch_failures']>0)
    allrows=rows
    rows=[r for r in allrows if not r['branch_failures']]
    groups=defaultdict(list);ranks=defaultdict(Counter)
    for r in rows:groups[(r['N'],r['base'],r['eta'],r['steps'],r['q'],r['policy'])].append(r)
    for _,ls in groups.items():
        for a,b in combinations(ls,2):
            t=B.cm_box(a['actual_box'],b['actual_box'])
            if t not in ('smaller','larger'):continue
            L=('all','eta'+str(a['eta']),a['base'],'q'+str(a['q']),a['policy'])+(('same-order',) if a['p']==b['p'] else ())
            for p in PRED+('actual_unsigned','true_flow_target'):
                if p=='actual_unsigned':boxa,boxb=a['actual_local_unsigned_box'],b['actual_local_unsigned_box']
                elif p=='true_flow_target':boxa,boxb=a['true_flow_box'],b['true_flow_box']
                else:
                    if p not in a['predictions'] or p not in b['predictions']:continue
                    boxa,boxb=a['predictions'][p]['box'],b['predictions'][p]['box']
                z=B.cm_box(boxa,boxb)
                for l in L:ranks['/'.join((l,p))][('concordant' if z==t else 'unresolved' if z=='unresolved' else 'discordant')]+=1
    subsets=[('all',rows),('linear',[r for r in rows if not r['eta']]),('nonlinear',[r for r in rows if r['eta']])]
    for q in (11,24,53,113):subsets.append(('q'+str(q),[r for r in rows if r['q']==q]))
    for base,*_ in B.BASES:
        subsets.append((base,[r for r in rows if r['base']==base]))
        for kind in ('gauss','lobatto','radau'):subsets.append((base+'-'+kind,[r for r in rows if r['base']==base and r['method'].startswith(kind)]))
    S={}
    for label,ls in subsets:
        S[label]=dict(actual=stat([r['actual_global'] for r in ls]),stored_over_flow=stat([r['stored_over_flow'] for r in ls]),predictions={})
        for p in PRED:
            obs=[r['predictions'][p] for r in ls if p in r['predictions']]
            S[label]['predictions'][p]=dict(relative=stat([z['relative'] for z in obs]),unresolved=sum(z['relative'] is None for z in obs),
                                            cert1pct=sum(z['cert1pct'] for z in obs),cert10pct=sum(z['cert10pct'] for z in obs),failed=len(ls)-len(obs))
    fused_vs_separate={}
    for k,kk in zip(PRACTICAL,COMBINED):
        cnt=Counter();rat=[]
        for r in rows:
            p=r['predictions']
            if k not in p or kk not in p or p[k]['relative'] is None or p[kk]['relative'] is None:
                cnt['unresolved']+=1;continue
            a=p[k]['relative'];b=p[kk]['relative']
            # Descriptive ratios of enclosure midpoints, NOT exact rankings.
            if a>0:rat.append(b/a)
        fused_vs_separate[kk]=dict(ratio=stat(rat),unresolved=cnt['unresolved'])
    return dict(fused_vs_separate=fused_vs_separate,plans=plans,trajectories=len(allrows),eligible_trajectories=len(rows),steps=sum(r['steps'] for r in allrows),failures=failures,checks=dict(checks),native_stops=dict(stops),
                branch=dict(branches),max_branch_depth=max((r['max_branch_depth'] for r in allrows),default=0),
                max_reference_width=max((r['max_reference_width'] for r in rows),default=0),
                max_reference_beta=max((r['max_reference_beta'] for r in rows),default=0),
                max_reference_tube=max((r['max_tube_radius'] for r in rows),default=0),
                max_oracle_beta=max((r['max_oracle_beta'] for r in rows),default=0),
                max_tangent_norm=max((r['max_tangent_norm'] for r in rows),default=0),
                max_exact_root_tangent_norm=max((r['max_exact_root_tangent_norm'] for r in rows),default=0),
                predictor_failures=dict(predfails),ranks={k:dict(v) for k,v in ranks.items()},strata=S)

def main():
    mode=sys.argv[1] if len(sys.argv)>1 else 'tiny'
    Ns=(2,) if mode=='tiny' else (2,4,6)
    if len(sys.argv)>2:
        Ns=(int(sys.argv[2]),)
        assert Ns[0] in (2,4,6)
    qs=(11,113) if mode=='tiny' else (11,24,53,113)
    bs=B.BASES[:1] if mode=='tiny' else B.BASES
    rows=[];fails=[];plans=0
    for N in Ns:
        block=[];bf=[];np=0
        for k in ('gauss','lobatto','radau'):
            A=B.tableaux(N,k)
            for q in qs:
                M=B.store_method(A,q)
                for base,eta,nn,p in product(bs,(0,4),(4,16),POL):
                    np+=1
                    try:r=trajectory(A,M,base+(eta,),nn,q,p);block.append(r)
                    except (ArithmeticError,ZeroDivisionError,OverflowError,ValueError) as e:
                        bf.append(dict(method=A['name'],q=q,base=base[0],eta=eta,steps=nn,policy=p,error=str(e)))
                print('PROGRESS',A['name'],q,len(block),len(bf),file=sys.stderr,flush=True)
        raw=json.dumps(dict(records=block,failures=bf),sort_keys=True,separators=(',',':'),allow_nan=False)+'\n'
        z=summary(block,bf,np);z['detail_sha256']=hashlib.sha256(raw.encode()).hexdigest()
        print(json.dumps(dict(N=N,summary=z),sort_keys=True,separators=(',',':'),allow_nan=False),flush=True)
        rows.extend(block);fails.extend(bf);plans+=np
        # Keep cache bounded across blocks.
        B.DCACHE.clear();B.LCACHE.clear()
    if len(Ns)>1:
        raw=json.dumps(dict(records=rows,failures=fails),sort_keys=True,separators=(',',':'),allow_nan=False)+'\n'
        z=summary(rows,fails,plans);z['detail_sha256']=hashlib.sha256(raw.encode()).hexdigest()
        print(json.dumps(dict(N='all',summary=z),sort_keys=True,separators=(',',':'),allow_nan=False),flush=True)
if __name__=='__main__':main()
