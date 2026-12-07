#!/usr/bin/env python3
"""Nonlinear diagonal implicit stage-solve controls (benign scalar cubic flows).

Dependency: the sibling implicit-native-stage-solve packet's exact arithmetic
and tableau reconstruction. All reference roots are rationally bracketed, not
estimated by rerunning the same Newton solver at high precision.
"""
from pathlib import Path
import sys,json,hashlib
from collections import Counter,defaultdict
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
                      "rk-accuracy-implicit-native-stage-solve"))
from native_stage_solve import (g,Q,Alg,ZERO,ONE,FORMATS,methods,mk,verify_methods,
    rn,iv_alg,iv_add,iv_sub,iv_scale,iv_square,iv_sum,iv_neg,
    accretive,solve,trans,sum0,dot,median,num_sqrt)

ROOT_BITS=640
TOL_POLICIES=("loose","tight","oracle-stages")
def point(x):return Q(x),Q(x)
def iv_mul(a,b):
    v=[x*y for x in a for y in b];return min(v),max(v)
def iv_div(a,b):
    assert b[0]>0 or b[1]<0
    return iv_mul(a,(ONE/b[1],ONE/b[0]))
def iv_cube(a):return a[0]**3,a[1]**3
def iv_point(a):return a[0]==a[1]
def iv_overlap(a,b):return max(a[0],b[0])<=min(a[1],b[1])
def intersect(a,b):
    assert iv_overlap(a,b),(a,b)
    return max(a[0],b[0]),min(a[1],b[1])
def around(a,b):return iv_sub(point(a),b)
def magnitude(a):
    a=iv_square(a)
    return num_sqrt((a[0]+a[1])/2)
def cmp_iv(a,b,same=False):
    a,b=iv_square(a),iv_square(b)
    if same or (iv_point(a) and a==b):return "tie"
    if a[1]<b[0]:return "better"
    if b[1]<a[0]:return "worse"
    return "unresolved"

@lru_cache(maxsize=100000)
def positive_root(k,v):
    """Exact monotone bracket for x+k x^3=v, k,v nonnegative."""
    assert k>=0 and v>=0
    if not k or not v:return point(v)
    lo,hi=ZERO,Q(g.ceil(v))
    tol=Q(1,2**ROOT_BITS)
    while hi-lo>tol:
        m=(lo+hi)/2
        val=m+k*m**3
        if val==v:return point(m)
        if val<v:lo=m
        else:hi=m
    assert lo+k*lo**3<=v<=hi+k*hi**3
    return lo,hi

def root(k,v):
    return positive_root(k,v) if v>=0 else iv_neg(positive_root(k,-v))
def root_box(k,v):
    assert k[0]>=0
    # Monotone in v; for positive root decreases with k, negative increases.
    a=root(k[1] if v[0]>=0 else k[0],v[0])
    b=root(k[0] if v[1]>=0 else k[1],v[1])
    return a[0],b[1]

def poly(t,forced):
    if not forced:return t*0,t*0
    return (Q(3,4)+t*(-Q(1,2)+t*(Q(3,8)+t*Q(1,4))),
            -Q(1,2)+t*(Q(3,4)+t*Q(3,4)))
def poly_box(t,forced):
    if not forced:return point(0),point(0)
    return (
        iv_add(point(Q(3,4)),iv_mul(t,iv_add(point(-Q(1,2)),
            iv_mul(t,iv_add(point(Q(3,8)),iv_scale(Q(1,4),t)))))),
        iv_add(point(-Q(1,2)),iv_mul(t,iv_add(point(Q(3,4)),iv_scale(Q(3,4),t)))))

def rhs(a,y,t,forced):
    u,gp=poly(t,forced);v=y-u
    return gp-((a*v)*v)*v

def tableau():
    ms=methods()
    out={n:ms[n] for n in ("Euler","midpoint","SDIRK2")}
    gam=Alg(1,-Q(1,2),2)
    out["trapezoid"]=(2,*mk([[0,0],[Q(1,2),Q(1,2)]],[Q(1,2),Q(1,2)]))
    out["TRBDF2"]=(2,*mk([[0,0,0],[gam,gam,0],[(1-gam)/2,(1-gam)/2,gam]],
                         [(1-gam)/2,(1-gam)/2,gam]))
    return out

def cases():
    out=[]
    for a in map(Q,["1/256","1/4","1","4","16","256",2**16,2**32]):
        band="small" if a<=Q(1,4) else "stiff" if a>=256 else "medium"
        for y in map(Q,["7/8","-11/16","1/16","3/2"]):
            out.append(("cubic",band,a,y,False))
        for y in map(Q,["3/4","7/8","1/4"]):
            out.append(("forced-cubic",band,a,y,True))
    return out

def reference(A,b,c,a,y,forced,stiff):
    """Independent interval triangular solve, with monotone isolated roots."""
    A=[[iv_alg(v) for v in r] for r in A]
    b=[iv_alg(v) for v in b]; c=[iv_alg(v) for v in c]
    Y=[];F=[];V=[]
    for i,row in enumerate(A):
        t,dp=poly_box(c[i],forced)
        B=iv_add(point(y),iv_sum(iv_mul(row[j],F[j]) for j in range(i)))
        v=iv_sub(iv_add(B,iv_mul(row[i],dp)),t)
        k=iv_scale(a,row[i]);assert k[0]>=0
        v=root_box(k,v);Y.append(iv_add(t,v));V.append(v)
        F.append(iv_sub(dp,iv_scale(a,iv_cube(v))))
    out=iv_add(point(y),iv_sum(iv_mul(w,f) for w,f in zip(b,F)))
    if stiff:out=intersect(out,Y[-1])
    return Y,V,out

def sqrt_box(v):
    assert v>=0
    n,d=v.numerator,v.denominator
    k=g.isqrt((n<<(2*ROOT_BITS))//d)
    return Q(k,2**ROOT_BITS),Q(k+1,2**ROOT_BITS)

def flow(a,y,forced):
    u0=y-poly(ZERO,forced)[0]
    den=sqrt_box(ONE+2*a*u0*u0)
    end=iv_div(point(u0),den)
    return iv_add(point(poly(ONE,forced)[0]),end)

def newton(k,v,tol,q):
    """Actual target-precision safeguarded scalar Newton, no exact oracle."""
    assert k>=0
    if not k or not v:return v,0,"direct"
    sg=1 if v>0 else -1;u=abs(v)
    lo=g.mpfr(0);hi=u;x=u
    def residual(x):return x+((k*x)*x)*x-u
    threshold=tol*max(g.mpfr(1),u)
    for it in range(1,q+129):
        r=residual(x)
        if abs(r)<=threshold:return sg*x,it,"residual-met"
        if r>0:hi=x
        else:lo=x
        dr=1+(3*k*x)*x
        xn=x-r/dr
        if not lo<xn<hi:
            xn=(lo+hi)/2
        if not lo<xn<hi or xn==x:
            # Stagnation is not reported as meeting the tolerance.
            best=min((lo,hi,x),key=lambda s:abs(residual(s)))
            return sg*best,it,"stagnated"
        x=xn
    return sg*x,q+128,"iteration-cap"

def native_stages(A,b,c,a,y,forced,policy,oracle,q):
    if policy=="oracle-stages":
        Y=[]
        for lo,hi in oracle:
            l,h=rn(lo),rn(hi)
            if l!=h:raise ArithmeticError("oracle-stage rounding unresolved")
            Y.append(l)
        return Y,[rhs(a,v,t,forced) for v,t in zip(Y,c)],[],[]
    tol=g.mpfr(2)**(-(q//2) if policy=="loose" else -(q+1))
    Y=[];F=[];status=[];iters=[]
    for i,row in enumerate(A):
        if not row[i]:
            assert all(not v for v in row)
            Y.append(y);F.append(rhs(a,y,c[i],forced))
            status.append("explicit");iters.append(0);continue
        u,gp=poly(c[i],forced)
        v=y+sum0(row[j]*F[j] for j in range(i))
        v=v+row[i]*gp-u
        k=a*row[i]
        w,it,st=newton(k,v,tol,q)
        Y.append(w+u);F.append(rhs(a,Y[-1],c[i],forced))
        status.append(st);iters.append(it)
    return Y,F,status,iters


def conditional_best(row,previous,a,y,t,forced,q):
    """Exact residual floor for one stage, with predecessors fixed.

    Returns a q-representable state minimizing the exact scalar stage
    residual over the entire format, and the exact minimum magnitude.
    The only possible minimizers straddle the unique real root.
    """
    u,dp=poly(t,forced)
    V=y+dot(row[:len(previous)],previous)+row[len(previous)]*dp-u
    K=a*row[len(previous)]
    assert K>0
    box=iv_add(point(u),root(K,V))
    def rr(x):
        v=x-u
        return v+K*v**3-V
    with g.context(precision=q,round=g.RoundDown):
        low=(g.mpfr(box[0]),g.mpfr(box[1]))
    with g.context(precision=q,round=g.RoundUp):
        high=(g.mpfr(box[0]),g.mpfr(box[1]))
    if low[0]==low[1] and high[0]==high[1]:
        candidates=[Q(low[0]),Q(high[0])]
        assert rr(candidates[0])<=0<=rr(candidates[1])
    else:
        # An exactly representable root can straddle rounding endpoints.
        candidates=[Q(v) for v in low+high if rr(Q(v))==0]
        if not candidates:raise ArithmeticError("conditional adjacent grid unresolved")
    best=min(candidates,key=lambda v:(abs(rr(v)),v))
    return best,abs(rr(best)),abs(V)

def main():
    ms=tableau();paid=verify_methods(ms);cc=cases()
    refs={}
    for name,(p,A,b,c) in ms.items():
        stiff=(b==A[-1])
        for dom,band,a,y,forced in cc:
            refs[(name,dom,a,y)]=reference(A,b,c,a,y,forced,stiff)
    flows={(dom,a,y):flow(a,y,forced) for dom,band,a,y,forced in cc}
    compare=defaultdict(Counter);ratios=defaultdict(list)
    checks=Counter();counts=Counter();statuses=Counter();iterations=defaultdict(list)
    magnitude_rows=defaultdict(list);dominant=defaultdict(Counter);failures=[]
    widths=defaultdict(list);floorcounts=Counter();floorratios=defaultdict(list)
    stage_matches=Counter()
    for name,(p,A,b,c) in ms.items():
        for q in FORMATS:
            with g.context(precision=q,round=g.RoundToNearest):
                An=[[rn(v) for v in r] for r in A];bn=[rn(v) for v in b];cn=[rn(v) for v in c]
            Aq=[list(map(Q,r)) for r in An];bq=list(map(Q,bn));cq=list(map(Q,cn))
            s=len(bq);start=1 if not any(Aq[0]) else 0
            AI=[r[start:] for r in Aq[start:]];bi=bq[start:]
            ell=solve(trans(AI),bi)
            theta=bq[0]-dot(ell,[r[0] for r in Aq[start:]]) if start else ZERO
            zeta=ONE-sum0(ell)
            ac=accretive(AI,bi)
            checks["active-accretive-format"]+=ac
            stiff=(bq==Aq[-1]);assert stiff==(theta==0 and zeta==0 and ell==[ZERO]*(len(ell)-1)+[ONE])
            for dom,band,a,y,forced in cc:
                exact=refs[(name,dom,a,y)][-1];oracle=flows[(dom,a,y)]
                Yref,Vref,stored=reference(Aq,bq,cq,a,y,forced,stiff)
                # All interval widths are exact rational; retain max display.
                widths["stored-stage"].extend(float(v[1]-v[0]) for v in Yref)
                widths["stored-output"].append(float(stored[1]-stored[0]))
                widths["intended-output"].append(float(exact[1]-exact[0]))
                coeff=iv_sub(stored,exact);trunc=iv_sub(exact,oracle)
                E={};stored_stage_vectors={}
                for policy in TOL_POLICIES:
                    counts["attempted"]+=1
                    try:
                        with g.context(precision=q,round=g.RoundToNearest):
                            an,yn=rn(a),rn(y);assert Q(an)==a and Q(yn)==y
                            Y,F,states,its=native_stages(An,bn,cn,an,yn,forced,policy,Yref,q)
                            yb=yn+dot(bn,F)
                            if stiff:ys=Y[-1]
                            else:
                                ys=rn(zeta)*yn+dot([rn(v) for v in ell],Y[start:])
                                if start:ys+=rn(theta)*F[0]
                            ym=(yb+ys)/2
                        assert all(g.is_finite(v) for v in Y+F+[yb,ys,ym])
                    except ArithmeticError as e:
                        failures.append([name,q,dom,str(a),str(y),policy,str(e)]);continue
                    E[policy]={}
                    for st,it in zip(states,its):
                        statuses[(policy,st)]+=1
                        if st!="explicit":iterations[policy].append(it)
                    Y=list(map(Q,Y));stored_stage_vectors[policy]=Y
                    Ftrue=[rhs(a,v,t,forced) for v,t in zip(Y,cq)]
                    r=[Y[i]-y-dot(Aq[i],Ftrue) for i in range(s)]
                    if start:assert r[0]==0
                    if policy in ("tight","oracle-stages"):
                        for i in range(start,s):
                            best,floor,V=conditional_best(Aq[i],Ftrue[:i],a,y,cq[i],forced,q)
                            current=abs(r[i]);assert floor<=current
                            floorcounts[(policy,"tested")]+=1
                            if current==floor:floorcounts[(policy,"minimizing")]+=1
                            if floor:
                                floorratios[policy].append(float(current/floor))
                            elif current:
                                floorcounts[(policy,"missed-zero")]+=1
                            threshold=Q(1,2**(q+1))*max(ONE,V)
                            if floor>threshold:
                                floorcounts[(policy,"infeasible-tight-exact")]+=1
                                if policy=="tight" and states[i]=="residual-met":
                                    floorcounts[(policy,"native-met-but-infeasible-exact")]+=1
                            if current>threshold:floorcounts[(policy,"above-tight-exact")]+=1
                    ybm=y+dot(bq,Ftrue)
                    ysm=zeta*y+dot(ell,Y[start:])+(theta*Ftrue[0] if start else 0)
                    assert ysm-ybm==dot(ell,r[start:]);checks["exact-residual-reconstruction"]+=1
                    # Exact zero residual implies that native stages are the
                    # unique stored method stages, by monotone triangular solve.
                    local=stored
                    if not any(r):
                        assert all(v[0]<=x<=v[1] for x,v in zip(Y,Yref))
                        local=intersect(stored,point(ybm));checks["exact-zero-residual"]+=1
                    mm=(ybm+ysm)/2
                    # Nonlinear averaged-Jacobian midpoint bound, when paid by
                    # positive definite D and active block exact accretivity.
                    if ac:
                        D=[]
                        for i in range(start,s):
                            hv=Y[i]-poly(cq[i],forced)[0]
                            v=Vref[i]
                            # a[(hv+v/2)^2+3v^2/4] avoids signed-square cancellation.
                            D.append(iv_scale(a,iv_add(iv_square(iv_add(point(hv),iv_scale(Q(1,2),v))),
                                                       iv_scale(Q(3,4),iv_square(v)))))
                        if all(v[0]>0 for v in D):
                            dn=iv_sum(iv_div(point(ell[i]**2/bi[i]),D[i]) for i in range(len(D)))
                            dr=iv_sum(iv_scale(bi[i]*r[start+i]**2,D[i]) for i in range(len(D)))
                            left=iv_scale(Q(4),iv_square(around(mm,local)))
                            right=iv_mul(dn,dr)
                            assert left[0]<=right[1],"mathematical midpoint bound violated"
                            checks["nonlinear-midpoint-certified" if left[1]<=right[0] else
                                   "nonlinear-midpoint-interval-overlap"]+=1
                        else:checks["nonlinear-midpoint-zero-derivative-guard"]+=1
                    rnorm=max(abs(v) for v in r)/abs(y)
                    magnitude_rows[(dom,band,policy,"residual")].append(float(rnorm))
                    for mode,ymath,ynative in [("weighted",ybm,Q(yb)),("stage",ysm,Q(ys)),("midpoint",mm,Q(ym))]:
                        solver=around(ymath,local);out=point(ynative-ymath)
                        native=around(ynative,local);total=around(ynative,oracle)
                        assert iv_add(solver,out)==native;checks["exact-output-channel"]+=1
                        # Full signed enclosure with correlated method endpoints.
                        assert iv_overlap(iv_add(iv_add(native,coeff),trunc),total)
                        E[policy][mode]=(ymath,ynative,solver,native,total)
                        terms={"solver":iv_square(solver),"output-roundoff":iv_square(out),
                               "coefficient":iv_square(coeff),"truncation":iv_square(trunc)}
                        win=[k for k in terms if all(terms[k][0]>terms[j][1] for j in terms if j!=k)]
                        dominant[(mode,policy)][win[0] if win else "not-strict"]+=1
                        for ch,v in (("solver",solver),("native",native),("output-roundoff",out)):
                            magnitude_rows[(dom,band,policy,mode,ch)].append(magnitude(iv_scale(ONE/abs(y),v)))
                    counts["completed"]+=1
                for policy in ("tight","loose"):
                    if policy in stored_stage_vectors and "oracle-stages" in stored_stage_vectors:
                        stage_matches[(policy,"compared")]+=1
                        if stored_stage_vectors[policy]==stored_stage_vectors["oracle-stages"]:
                            stage_matches[(policy,"all-stages-identical")]+=1
                for policy in E:
                    base=E[policy]["weighted"]
                    for mode in ("stage","midpoint"):
                        alt=E[policy][mode]
                        for j,ch in [(2,"solver"),(3,"native"),(4,"total")]:
                            same=alt[0]==base[0] if j==2 else alt[1]==base[1]
                            val=cmp_iv(alt[j],base[j],same)
                            for group in (("all",),(dom,band),(name,str(q))):
                                key=(policy,mode,ch,*group)
                                compare[key][val]+=1
                                den=magnitude(base[j])
                                if den:ratios[key].append(magnitude(alt[j])/den)
                for other in ("loose","oracle-stages"):
                    if other not in E or "tight" not in E:continue
                    for mode in ("weighted","stage","midpoint"):
                        for j,ch in [(2,"solver"),(3,"native"),(4,"total")]:
                            alt,base=E["tight"][mode],E[other][mode]
                            val=cmp_iv(alt[j],base[j],alt[0]==base[0] if j==2 else alt[1]==base[1])
                            key=("tight-v-"+other,mode,ch,"all")
                            compare[key][val]+=1
                            den=magnitude(base[j])
                            if den:ratios[key].append(magnitude(alt[j])/den)
            print("completed",name,q,flush=True)
    detail={
        "cases":dict(Counter(dom for dom,*_ in cc)),
        "paid":paid,"counts":dict(counts),"checks":dict(checks),"failures":failures,
        "statuses":[[list(k),v] for k,v in sorted(statuses.items())],
        "iterations":{k:{"median":median(v),"max":max(v),"count":len(v)} for k,v in iterations.items()},
        "max_width":{k:max(v) for k,v in widths.items()},
        "conditional_floor_counts":[[list(k),v] for k,v in sorted(floorcounts.items())],
        "conditional_floor_ratios":{k:{"count":len(v),"median":median(v),"max":max(v)} for k,v in floorratios.items()},
        "stage_matches":[[list(k),v] for k,v in sorted(stage_matches.items())],
        "comparisons":[{"key":list(k),"counts":dict(sorted(v.items())),
                        "median_ratio":median(ratios[k])} for k,v in sorted(compare.items())],
        "magnitudes":[{"key":list(k),"median":median(v),"max":max(v),"zero":v.count(0),"count":len(v)}
                      for k,v in sorted(magnitude_rows.items())],
        "dominant":[{"key":list(k),"counts":dict(sorted(v.items()))} for k,v in sorted(dominant.items())]
    }
    full=json.dumps(detail,sort_keys=True,separators=(',',':'))
    if "--full" in sys.argv:print("DETAIL_JSON "+full)
    compact={k:v for k,v in detail.items() if k not in ("comparisons","magnitudes")}
    compact["detail_sha256"]=hashlib.sha256(full.encode()).hexdigest()
    compact["comparisons"]=[v for v in detail["comparisons"] if v["key"][3]=="all" or
        v["key"][3] in ("cubic","forced-cubic") and v["key"][2]=="native"]
    compact["magnitudes"]=[v for v in detail["magnitudes"] if v["key"][-1]=="residual" or
                          v["key"][-1]=="native" and v["key"][3] in ("weighted","stage")]
    print("RESULT_JSON "+json.dumps(compact,sort_keys=True,separators=(',',':')))
    print("PASS")

if __name__=="__main__":main()
