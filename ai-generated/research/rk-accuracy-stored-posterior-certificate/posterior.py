#!/usr/bin/env python3
"""Independent a posteriori certification of fused stored-map error estimate."""
from pathlib import Path
import sys,math,json,hashlib
from collections import Counter,defaultdict
from itertools import product,combinations
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'rk-accuracy-rotating-monotone-global'))
sys.path.insert(0,str(ROOT/'rk-accuracy-stored-tangent-propagation'))
import rotating_global as B
import stored_tangent as T
from rotating_global import Q,I,g,P,SCALE,iv,im,idot,isum,sv,av,vs,norm,n2,tr

def positive_gram(M,h,lower):
    """Exact Sylvester/LDL check of sym(B A^-1)+h*lower*B."""
    n=M['n'];a=M['Araw'];w=M['braw']
    assert all(x>0 for x in w) and lower>0
    U=B.solve_multi(a,[[Q(int(i==j)) for j in range(n)] for i in range(n)])
    assert B.mm(a,U)==B.eye(n)
    H=[[(w[i]*U[i][j]+w[j]*U[j][i])/2+h*lower*w[i]*int(i==j) for j in range(n)] for i in range(n)]
    V=[r[:] for r in H];p=[]
    for j in range(n):
        d=V[j][j]
        if d<=0:raise ArithmeticError('global uniqueness SPD check failed')
        p.append(d)
        for i in range(j+1,n):
            for k in range(j+1,n):V[i][k]-=V[i][j]*V[j][k]/d
    return min(p)

def native_fused(M,C,t,h,x,U,x1,policy,bits,E,check=False):
    """Standalone practical fused update + approximate inverse for certification."""
    n=M['n'];eta=C[4]
    with g.context(precision=bits,round=g.RoundToNearest):
        F=g.mpfr;hh=F(h);tt=F(t);u=list(map(F,U));yy=list(map(F,x));nout=list(map(F,x1));ee=list(map(F,E))
        assert list(map(Q,u))==U and list(map(Q,yy))==x and list(map(Q,nout))==x1 and list(map(Q,ee))==E
        a=[list(map(F,r)) for r in M['Araw']];b=list(map(F,M['braw']));c=list(map(F,M['craw']))
        D=[B.native_damping(C,tt+hh*z) for z in c]
        r,K,J=B.stages_rhs(a,D,u,yy,F(eta),hh)
        rhs=[v+ee[i%2] for i,v in enumerate(r)]
        W=B.solve_multi(J,[[rhs[i]]+[int(i==j) for j in range(2*n)] for i in range(2*n)])
        Z=[v[0] for v in W];L=[v[1:] for v in W]
        if check:assert Z==B.solve(J,rhs)
        G=T.Gblocks(C,D,u,False)
        if policy=='weighted':
            o=[yy[k]-hh*B.dot(b,[v[k] for v in K]) for k in range(2)]
            GZ=[B.mv(G[i],Z[2*i:2*i+2]) for i in range(n)]
            ef=[-hh*B.dot(b,[v[k] for v in GZ]) for k in range(2)]
            acc=ee
        elif M['kind']=='gauss':
            el=list(map(F,M['ellraw']));alpha=F(1)-sum(el)
            o=[alpha*yy[k]+B.dot(el,u[k::2]) for k in range(2)]
            ef=[B.dot(el,Z[k::2]) for k in range(2)]
            acc=[alpha*v for v in ee]
        else:
            o=u[-2:];ef=Z[-2:];acc=[F(0),F(0)]
        En=[(acc[k]+(nout[k]-o[k]))+ef[k] for k in range(2)]
        assert all(g.is_finite(v) for v in En+Z+sum(L,[]))
        return list(map(Q,En)),list(map(Q,Z)),[list(map(Q,row)) for row in L]

def block(A):
    return [[v*int(k==l) for v in row for l in range(2)] for row in A for k in range(2)]

def sumrows(L):
    return [[isum(r[k::2]) for k in range(2)] for r in L]

def msub(A,B0):
    return [sv(x,y) for x,y in zip(A,B0)]

def mscale(a,A):return [vs(a,r) for r in A]

def cubic_rem(V,d,eta):
    # g(V+d)-g(V)-G(V)d, radial cubic only.
    R=[]
    for i in range(0,len(V),2):
        v=V[i:i+2];z=d[i:i+2]
        a=2*idot(v,z);b=n2(z)
        R.extend([eta*(a*z[k]+b*v[k]+b*z[k]) for k in range(2)])
    return R

def posterior(M,C,D,h,xc,Uc,yn,Ebox,L0,eta):
    """Enclose stored exact output minus yn, given input xc+Ebox.

    No exact stage root or separately advanced reference is used here.
    Global uniqueness is established separately by positive_gram.
    """
    n=M['n'];m=2*n
    V=list(map(I,Uc));yc=list(map(I,xc));nextc=list(map(I,yn));L=[list(map(I,r)) for r in L0]
    r,K,J=B.stages_rhs(M['A'],D,V,yc,eta,h,True)
    G=T.Gblocks(C,D,V,True)
    LD=msub(B.eye(m),im(L,J))
    LE=sumrows(L);Lr=iv(L,r)
    S=sv(iv(LE,Ebox),Lr)
    alpha=max(z.upper() for z in S)
    rho=4*max(alpha,Q(1,SCALE))
    beta0=B.infnorm(LD)
    beta=beta0+B.infnorm(L)*h*B.infnorm(M['A'])*eta*(12*max(z.upper() for z in V)*rho+6*rho*rho)
    if not(beta<Q(1,2) and alpha+beta*rho<=rho):
        raise ArithmeticError('posterior stage contraction failed')
    LA=mscale(h,im(L,block(M['A'])))
    d=[I(-rho,rho) for i in range(m)]
    # Two fixed-point enclosure intersections, not numerical root solves.
    for j in range(2):
        RR=cubic_rem(V,d,eta)
        di=sv(av(S,iv(LD,d)),iv(LA,RR))
        d=[a.intersect(b) for a,b in zip(d,di)]
    RR=cubic_rem(V,d,eta)
    # Weighted output: H=h b^T G, Hb=h b^T (state-block actions).
    Hb=mscale(h,block([M['b']]))
    H=[[h*M['b'][i]*G[i][k][l] for i in range(n) for l in range(2)] for k in range(2)]
    E=block([M['ell']]);a=1-isum(M['ell'])
    Tw=msub(B.eye(2),im(H,LE))
    Tr=avmat(mscale(a,B.eye(2)),im(E,LE))
    # The approximate L leads to different tangents unless exactly inverse;
    # each complete expression nevertheless encloses the same exact output.
    bw=av(sv(B.stage_output(M,D,V,yc,eta,h,'weighted'),nextc),iv(H,Lr))
    br=sv(sv(B.stage_output(M,D,V,yc,eta,h,'reconstruction'),nextc),iv(E,Lr))
    dw=av(sv(av(bw,iv(Tw,Ebox)),iv(im(H,LD),d)),iv(msub(im(H,LA),Hb),RR))
    dr=sv(av(av(br,iv(Tr,Ebox)),iv(im(E,LD),d)),iv(im(E,LA),RR))
    # Also retain a directly evaluated stage enclosure as independent identity.
    Y=av(V,d);xin=av(yc,Ebox)
    nw=sv(B.stage_output(M,D,Y,xin,eta,h,'weighted'),nextc)
    nr=sv(B.stage_output(M,D,Y,xin,eta,h,'reconstruction'),nextc)
    out=[a.intersect(b).intersect(c).intersect(d) for a,b,c,d in zip(dw,dr,nw,nr)]
    return out,dict(beta=beta,rho=rho,alpha=alpha,stagewidth=max(z.width() for z in d),
                    weightedwidth=max(z.width() for z in dw),reconstructionwidth=max(z.width() for z in dr),
                    naivewidth=max(z.width() for z in nw))

def avmat(A,B0):return [av(x,y) for x,y in zip(A,B0)]

def rec_stats(l):return B.qstats(x for x in l if x is not None)
def accuracy_flags(v,t):
    a,b=norm(v),norm(t)
    return dict(relative=None if b.l<=0 else float(a.mid()/b.mid()),
                cert1pct=bool(b.l>0 and 100*a.u<=b.l),cert10pct=bool(b.l>0 and 10*a.u<=b.l),
                upper=None if b.l<=0 else float(a.qhi()/b.qlo()))

def posterior_path(A,M,C,nstep,q,policy,extra=16,oracle=True):
    h=Q(1,2*nstep);eta=C[4]
    pivot=positive_gram(M,h,C[1])
    x=B.Y0[:];ref=list(map(I,x));E=[Q(0),Q(0)];box=[I(0),I(0)]
    checks=Counter();stops=Counter();maxs=defaultdict(float);rat=[]
    for j in range(nstep):
        t=j*h
        D,key=B.get_damping(M,C,t,h,q)
        x1,U,st,it,nw,nr=B.native_step(M,C,t,h,x,q,policy)
        E1,Z,L=native_fused(M,C,t,h,x,U,x1,policy,q+extra,E,j==0)
        xc=sv(x,E);V=sv(U,Z);yn=sv(x1,E1)
        ob,stats=posterior(M,C,D,h,xc,V,yn,box,L,eta)
        for k,val in stats.items():maxs[k]=max(maxs[k],float(val))
        eb=sv(list(map(I,E1)),ob)
        # Independent comparison does not enter posterior(); reference advances
        # separately from own previous input interval and high-precision root.
        if oracle:
            if eta:
                root=B.certify(M,D,x,eta,h)
                ref,*_=T.reference_nonlinear(M,C,D,ref,h,x,root,checks)
            else:
                if key not in B.LCACHE:B.LCACHE[key]=B.certify_linear(M,D,h)
                ref=iv(B.LCACHE[key][0],ref)
            actual=sv(list(map(I,x1)),ref)
            assert all(a.overlap(b) for a,b in zip(eb,actual));checks['independent_reference_overlap']+=1
            cn=norm(eb);an=norm(actual);assert cn.overlap(an)
            checks['independent_norm_overlap']+=1
        checks['posterior_root_tube']+=1;checks['four_output_formula_intersections']+=1
        checks['standalone_fused_column']+=int(j==0)
        stops[st]+=1;stops['iterations']+=it
        x,E,box=x1,E1,ob
    e=sv(list(map(I,E)),box);radii=[I(v.rad()) for v in e]
    pred=accuracy_flags(box,e);mid=accuracy_flags(radii,e)
    if oracle:
        actual=sv(list(map(I,x)),ref);pred_oracle=accuracy_flags(sv(list(map(I,E)),actual),actual)
        disp_mid=accuracy_flags(sv([I(v.mid()) for v in e],actual),actual)
    else:actual=None;pred_oracle=None;disp_mid=None
    return dict(method=A['name'],N=A['N'],p=A['p'],base=C[0],eta=eta,steps=nstep,q=q,policy=policy,extra=extra,
                global_unique_pivot=float(pivot),checks=dict(checks),stops=dict(stops),maxs=dict(maxs),
                predictor_bound=pred,midpoint_bound=mid,pred_oracle=pred_oracle,mid_oracle=disp_mid,
                certificate_box=B.box(norm(e)),actual_box=B.box(norm(actual)) if oracle else None,
                relative_component_width=None if norm(e).l<=0 else float(norm(radii).qhi()/norm(e).qlo()))

def summ(rows,fail,plans):
    checks=Counter();stops=Counter();mx=defaultdict(float)
    for r in rows:
        checks.update(r['checks']);stops.update(r['stops'])
        for k,v in r['maxs'].items():mx[k]=max(mx[k],v)
    strata={}
    for label,ls in [('all',rows),('linear',[r for r in rows if not r['eta']]),('nonlinear',[r for r in rows if r['eta']])]+[(str(q),[r for r in rows if r['q']==q]) for q in (11,24,53,113)]+[(b[0],[r for r in rows if r['base']==b[0]]) for b in B.BASES]:
        o={}
        for k in ('predictor_bound','midpoint_bound','pred_oracle','mid_oracle'):
            vals=[r[k] for r in ls if r[k] is not None]
            o[k]=dict(relative=rec_stats(v['relative'] for v in vals),upper=rec_stats(v['upper'] for v in vals),
                      unresolved=sum(v['relative'] is None for v in vals),cert1pct=sum(v['cert1pct'] for v in vals),cert10pct=sum(v['cert10pct'] for v in vals))
        strata[label]=o
    groups=defaultdict(list);ranks=Counter();rsame=Counter()
    for r in rows:groups[tuple(r[k] for k in ('N','base','eta','steps','q','policy'))].append(r)
    for ls in groups.values():
        for a,b in combinations(ls,2):
            t=B.cm_box(a['actual_box'],b['actual_box'])
            if t not in ('smaller','larger'):continue
            z=B.cm_box(a['certificate_box'],b['certificate_box'])
            k='correct' if z==t else z if z=='unresolved' else 'wrong'
            ranks[k]+=1
            if a['p']==b['p']:rsame[k]+=1
    raw=json.dumps(dict(records=rows,failures=fail),sort_keys=True,separators=(',',':'),allow_nan=False)+'\n'
    return dict(plans=plans,paths=len(rows),steps=sum(r['steps'] for r in rows),failures=fail,checks=dict(checks),stops=dict(stops),
                maxs=dict(mx),ranks=dict(ranks),same_order_ranks=dict(rsame),strata=strata,
                uniqueness_min_pivot=min((r['global_unique_pivot'] for r in rows),default=0),
                raw_sha256=hashlib.sha256(raw.encode()).hexdigest())

def main():
    mode=sys.argv[1] if len(sys.argv)>1 else 'tiny'
    Ns=(2,) if mode=='tiny' else (2,4,6)
    if len(sys.argv)>2:Ns=(int(sys.argv[2]),)
    qs=(11,113) if mode=='tiny' else (11,24,53,113)
    bs=B.BASES[:1] if mode=='tiny' else B.BASES
    rows=[];fails=[];plans=0
    for N in Ns:
        block=[];bf=[];np=0
        for k in ('gauss','lobatto','radau'):
            A=B.tableaux(N,k)
            for q in qs:
                M=B.store_method(A,q)
                for base,eta,nn,p in product(bs,(0,4),(4,16),T.POL):
                    np+=1
                    try:r=posterior_path(A,M,base+(eta,),nn,q,p);block.append(r)
                    except (ArithmeticError,ZeroDivisionError,OverflowError,ValueError) as ex:
                        bf.append(dict(method=A['name'],q=q,base=base[0],eta=eta,steps=nn,policy=p,error=str(ex)))
                print('PROGRESS',A['name'],q,len(block),len(bf),file=sys.stderr,flush=True)
        print(json.dumps(dict(N=N,summary=summ(block,bf,np)),sort_keys=True,separators=(',',':'),allow_nan=False),flush=True)
        rows.extend(block);fails.extend(bf);plans+=np
        B.DCACHE.clear();B.LCACHE.clear()
    if len(Ns)>1:print(json.dumps(dict(N='all',summary=summ(rows,fails,plans)),sort_keys=True,separators=(',',':'),allow_nan=False),flush=True)
if __name__=='__main__':main()
