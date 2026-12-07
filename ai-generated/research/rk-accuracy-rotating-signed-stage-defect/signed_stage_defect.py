#!/usr/bin/env python3
"""Signed principal and exact-stage-residual predictors on the rotating panel."""
import sys,json,hashlib,math
from collections import Counter,defaultdict
from itertools import product,combinations
from functools import lru_cache
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'rk-accuracy-rotating-monotone-global'))
import rotating_global as B
from rotating_global import I,Q,SCALE,P,K,g,isum,idot,iv,im,tr,mv,av,sv,vs,norm,n2,positive,sincos,expneg

PRED=('principal','two_grades','three_grades','stage_resolvent','stage_newton_output','oracle_linearized')

def time_coeff(C,tv,c,n):
    """Coefficient of h^k in D(tv+c h), k=0..n-1."""
    _,l,k,w,eta=C
    sn,cs=sincos(I(2*w*tv))
    cseq=(cs,-sn,-cs,sn);sseq=(sn,cs,-sn,-cs)
    d=(l-k)/2;m=(l+k)/2
    out=[];v=I(1);a=2*w*c
    for j in range(n):
        u=d*v*cseq[j%4];z=d*v*sseq[j%4]
        m0=m if j==0 else 0
        out.append([[m0+u,z],[z,m0-u]])
        v=v*a/(j+1)
    return out

def force_coeff(D,Y,R,j,eta):
    z=[isum(D[k][i][l]*Y[j-k][l] for k in range(j+1) for l in range(2)) for i in range(2)]
    if eta:
        R.append(isum(idot(Y[k],Y[j-k]) for k in range(j+1)))
        z=[z[i]+eta*isum(R[k]*Y[j-k][i] for k in range(j+1)) for i in range(2)]
    return z

def local_jets(M,C,tv,y,h):
    """Formal h-series via causal degree recurrence, for implicit too."""
    p=M['p'];s=M['n'];eta=C[4];m=p+3
    D=[time_coeff(C,tv,c,m) for c in M['c']]
    De=time_coeff(C,tv,I(1),m)
    y=list(map(I,y));Y=[[y[:]] for _ in range(s)]
    F=[[] for _ in range(s)];R=[[] for _ in range(s)]
    Z=[y[:]];Re=[];defects=[];checks=0
    for j in range(m):
        if j:
            for i in range(s):Y[i].append([-idot(M['A'][i],[F[k][j-1][l] for k in range(s)]) for l in range(2)])
        for i in range(s):F[i].append(force_coeff(D[i],Y[i],R[i],j,eta))
        coef=[-idot(M['b'],[F[k][j][l] for k in range(s)]) for l in range(2)]
        Z.append(vs(Q(-1,j+1),force_coeff(De,Z,Re,j,eta)))
        d=sv(coef,Z[-1])
        if j+1<=p:
            assert all(x.l<=0<=x.u for x in d)
            checks+=2
        else:defects.append(vs(h**(j+1),d))
    assert len(defects)==3
    return [defects[0],av(defects[0],defects[1]),av(av(defects[0],defects[1]),defects[2])],defects,checks

def stage_flow_matrix(C,t0,t1):
    # Enclose the same exact arbitrary-start map at an algebraic stage time.
    _,l,k,w,eta=C
    dur=t1-t0;assert dur.l>=0
    if dur.l==dur.u==0:return [[I(int(i==j)) for j in range(2)] for i in range(2)],[[I(0) for j in range(2)] for i in range(2)]
    gap=I((k-l)**2-4*w*w).root()
    a=(I(l+k)-gap)/2;d=(I(l+k)+gap)/2
    assert gap.l>0 and a.l>0
    L=[[-I(l),I(w)],[-I(w),-I(k)]]
    Pa=[[(L[i][j]+d*int(i==j))/gap for j in range(2)] for i in range(2)]
    Pd=[[int(i==j)-Pa[i][j] for j in range(2)] for i in range(2)]
    ea,ed=expneg(a*dur),expneg(d*dur)
    E=[[ea*x+ed*y for x,y in zip(r,s)] for r,s in zip(Pa,Pd)]
    H=[[I(0) for j in range(2)] for i in range(2)]
    for a0,F in ((a,Pa),(d,Pd)):
        for d0,G in ((a,Pa),(d,Pd)):
            rate=a0+d0
            v=(1-expneg(rate*dur))/rate
            U=im(tr(F),G)
            H=[[H[i][j]+v*U[i][j] for j in range(2)] for i in range(2)]
    U,V=B.rot(w,t0),B.rot(w,t1)
    return im(im(V,E),tr(U)),im(im(U,H),tr(U))

def apply_flow(MH,y,eta):
    M,H=MH;z=iv(M,y)
    if not eta:return z
    r=1+2*eta*positive(idot(y,iv(H,y)))
    return vs(1/r.root(),z)

FCACHE={}
def exact_nodes(M,C,tv,h,y):
    key=(M['name'],C[:4],tv,h)
    if key not in FCACHE:FCACHE[key]=[stage_flow_matrix(C,tv,I(tv)+h*c) for c in M['c']]
    Y=[]
    for H in FCACHE[key]:Y.extend(apply_flow(H,list(map(I,y)),C[4]))
    return Y

def linear_action(J,R):
    """Certified unique solution of J z=R via fixed dyadic preconditioner."""
    with g.context(precision=P):
        L=B.center_inverse(B.midmatrix(J))
    beta=B.invdef(L,J)
    if beta>=Q(1,2):raise ArithmeticError('linearized stage inverse enclosure')
    V=iv(L,R)
    rho=beta/(1-beta)*max(v.upper() for v in V)
    Z=[v+I(-rho,rho) for v in V]
    return Z,beta,L

def stage_resolvent(M,C,tv,h,y,D,exact):
    """One exact-node Newton/resolvent prediction without solving full nonlinear stages."""
    eta=C[4];s=M['n'];A=M['A'];X=exact_nodes(M,C,tv,h,y)
    R,F,J=B.stages_rhs(A,D,X,list(map(I,y)),eta,h,True)
    Z,beta,W=linear_action(J,[-r for r in R])
    XZ=av(X,Z)
    # Linearized slopes at exact stage samples.
    G=[]
    for i in range(s):
        v=X[2*i:2*i+2]
        G.append([[D[i][k][l]+eta*(n2(v)*int(k==l)+2*v[k]*v[l]) for l in range(2)] for k in range(2)])
    Wlin=[av(F[i],iv(G[i],Z[2*i:2*i+2])) for i in range(s)]
    yl=[I(y[k])-h*idot(M['b'],[z[k] for z in Wlin]) for k in range(2)]
    yn=B.stage_output(M,D,XZ,y,eta,h,'weighted')
    if M['kind']!='gauss':
        # Linearized implicit equation implies endpoint reconstruction equals linearized slopes.
        assert all(a.overlap(b) for a,b in zip(yl,XZ[-2:]))
    return [sv(yl,exact),sv(yn,exact)],Z,R,X,G,J

def stat(x):return B.qstats(v for v in x if v is not None)
def ratio(a,b):return B.safelyratio(a,b)
def ratio_checked(num,den,checks,label):
    n,d=norm(num),norm(den)
    if d.l<=0:
        checks[label+'_unresolved']+=1;return None
    checks[label+'_positive']+=1
    return float(n.mid()/d.mid())

def nonlinear_remainder_check(M,C,h,X,Z,G,J,Y,real,lin,checks):
    # Exact cubic remainder and shifted (slope) resolvent identities.
    eta=C[4];s=M['n'];e=sv(Y,X);eZ=sv(e,Z)
    Rem=[];dG=[]
    for i in range(s):
        x=X[2*i:2*i+2];u=e[2*i:2*i+2];v=eZ[2*i:2*i+2]
        r2=n2(u);cross=2*idot(x,u)
        rr=[eta*(cross*u[k]+r2*x[k]+r2*u[k]) for k in range(2)]
        Rem.extend(rr);dG.extend(av(iv(G[i],v),rr))
    Arem=[h*idot(M['A'][i],Rem[k::2]) for i in range(s) for k in range(2)]
    assert all(x.l<=0<=x.u for x in av(iv(J,eZ),Arem))
    # (I+h G A)^{-1}Rem = G(e-Z)+Rem by the direct stage identity.
    Ads=[h*idot(M['A'][i],dG[k::2]) for i in range(s) for k in range(2)]
    GAds=[]
    for i in range(s):GAds.extend(iv(G[i],Ads[2*i:2*i+2]))
    assert all(x.l<=0<=x.u for x in sv(av(dG,GAds),Rem))
    out=[-h*idot(M['b'],dG[k::2]) for k in range(2)]
    assert all(a.overlap(b) for a,b in zip(out,sv(real,lin)))
    checks['nonlinear_dual_resolvent_remainder']+=1
def trajectory(M,Mq,C,nsteps):
    H=Q(1,2);h=H/nsteps;y=B.Y0[:];eta=C[4];q=113
    signed={k:[I(0),I(0)] for k in PRED};glob=[I(0),I(0)]
    checks=Counter();rows=[];max_width=Q(0)
    for j in range(nsteps):
        tv=j*h;t1=tv+h;D,key=B.get_damping(M,C,tv,h,0)
        if eta:actual,Y,_,_,_=B.certify(M,D,y,eta,h)
        else:actual,_=B.local_linear(M,D,h,key,y);Y=None
        exact=B.flow(C,tv,t1,list(map(I,y)))
        real=sv(actual,exact);F0,J=B.flow(C,t1,H,exact,True)
        direct=B.flow(C,tv,H,list(map(I,y)))
        assert all(x.overlap(z) for x,z in zip(F0,direct))
        transported=sv(B.flow(C,t1,H,actual),direct);glob=av(glob,transported)
        jets,deltas,paid=local_jets(M,C,tv,y,h);checks['paid_coefficients']+=paid
        res,Z,R,X,G,JX=stage_resolvent(M,C,tv,h,y,D,exact)
        if eta:nonlinear_remainder_check(M,C,h,X,Z,G,JX,Y,real,res[0],checks)
        if not eta:
            for est in res:
                assert all(a.overlap(b) for a,b in zip(est,real));checks['linear_resolvent_exact']+=1
        ests=dict(zip(PRED,jets+res+[real]))
        for k,est in ests.items():signed[k]=av(signed[k],iv(J,est))
        if not eta:
            for k in ('stage_resolvent','stage_newton_output','oracle_linearized'):
                assert all(x.overlap(v) for x,v in zip(iv(J,ests[k]),transported))
                checks['linear_global_transport']+=1
        # Strict signed local norm boxes kept in detail; ratios are midpoint summaries.
        nactual=B.magnitude(real)
        local=dict(actual=nactual,next_over_principal=ratio_checked(deltas[1],deltas[0],checks,'principal_denominator'),
                   third_over_second=ratio_checked(deltas[2],deltas[1],checks,'second_denominator'),
                   residual=B.magnitude(R),correction=B.magnitude(Z))
        for k in PRED:local[k]=dict(norm=B.magnitude(ests[k]),relative_discrepancy=ratio_checked(sv(ests[k],real),real,checks,'local_denominator'))
        rows.append(local)
        max_width=max(max_width,*(v.width() for est in ests.values() for v in est))
        # Native trajectory same specified reconstruction implementation as the prior panel.
        y,_,st,it,_,_=B.native_step(Mq,C,tv,h,y,q,'reconstruction')
        checks['native_'+st]+=1
    actual_norm=norm(glob);actual=float(actual_norm.mid())
    res=dict(method=M['name'],N=M['N'],p=M['p'],base=C[0],eta=eta,steps=nsteps,
             checks=dict(checks),actual=actual,actual_box=B.box(actual_norm),max_width=float(max_width),
             local={k:stat([r[k]['relative_discrepancy'] for r in rows]) for k in PRED},
             next_over_principal=stat([r['next_over_principal'] for r in rows]),
             third_over_second=stat([r['third_over_second'] for r in rows]),
             native_end=[str(z) for z in y])
    res['predictions']={k:dict(norm=B.magnitude(v),relative_discrepancy=ratio_checked(sv(v,glob),glob,checks,'global_denominator'),
                                  norm_ratio=ratio_checked(v,glob,checks,'global_denominator'),box=B.box(norm(v))) for k,v in signed.items()}
    res['checks']=dict(checks)
    return res,rows

def summary(rs,locs,fail):
    checks=Counter()
    for r in rs:checks.update(r['checks'])
    by={};concordance=defaultdict(Counter)
    for name,f in [('all',lambda r:True),('linear',lambda r:not r['eta']),('nonlinear',lambda r:r['eta']!=0)]+[(k,lambda r,kk=k:r['base']==kk) for k,*_ in B.BASES]+[(k+'-nonlinear',lambda r,kk=k:r['base']==kk and r['eta']!=0) for k,*_ in B.BASES]:
        subset=[(r,l) for r,l in zip(rs,locs) if f(r)]
        V={}
        for k in PRED:
            V[k]=dict(local=stat([v[k]['relative_discrepancy'] for r,l in subset for v in l]),global_error=stat([r['predictions'][k]['relative_discrepancy'] for r,l in subset]),
                      global_ratio=stat([r['predictions'][k]['norm_ratio'] for r,l in subset]))
        V['next_over_principal']=stat([z['next_over_principal'] for r,l in subset for z in l])
        by[name]=V
    groups=defaultdict(list)
    for r in rs:groups[(r['N'],r['base'],r['eta'],r['steps'])].append(r)
    for k,V in groups.items():
        for a,b in combinations(V,2):
            t=B.cm_box(a['actual_box'],b['actual_box'])
            if t not in ('larger','smaller'):continue
            for z in PRED:
                tt=B.cm_box(a['predictions'][z]['box'],b['predictions'][z]['box'])
                for lab in ('all','base-'+a['base'],'eta-'+str(a['eta']))+ (('same-order',) if a['p']==b['p'] else ()):
                    key=lab+'/'+z
                    concordance[key][('concordant' if t==tt else 'unresolved' if tt=='unresolved' else 'discordant')]+=1
    return dict(records=len(rs),steps=sum(r['steps'] for r in rs),checks=dict(checks),failures=fail,
                largest_pred_coordinate_width=max(r['max_width'] for r in rs),summary=by,
                concordance={k:dict(v) for k,v in concordance.items()})
def main():
    mode=sys.argv[1] if len(sys.argv)>1 else 'full';rs=[];loc=[];fail=[]
    Nset=(2,) if mode=='tiny' else (2,4,6)
    for N,k in product(Nset,('gauss','lobatto','radau')):
        M=B.tableaux(N,k);Mq=B.store_method(M,113)
        for base,eta,nn in product(B.BASES[:1] if mode=='tiny' else B.BASES,(0,4),(4,16)):
            C=base+(eta,)
            try:r,l=trajectory(M,Mq,C,nn);rs.append(r);loc.append(l)
            except (ArithmeticError,ValueError,OverflowError) as e:fail.append(dict(method=M['name'],base=C[0],eta=eta,steps=nn,message=str(e)))
        print('PROGRESS',M['name'],len(rs),len(fail),file=sys.stderr,flush=True)
    # Detailed local values can be reproduced, but the compact record table suffices for comparison replay.
    raw=json.dumps(dict(records=rs,local_detail=loc,failures=fail),sort_keys=True,separators=(',',':'),allow_nan=False)+'\n'
    out=summary(rs,loc,fail);out['detail_sha256']=hashlib.sha256(raw.encode()).hexdigest()
    print(json.dumps(out,sort_keys=True,separators=(',',':'),allow_nan=False))
if __name__=='__main__':main()
