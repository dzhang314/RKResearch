#!/usr/bin/env python3
"""Exact correlated mantissa conditioning on the frozen ordinary tableau panel."""
import argparse,collections,gzip,hashlib,itertools,json,math,sys,time
from pathlib import Path
import gmpy2 as G
from flint import arb,ctx
import numpy as np
FORMATS=(11,24,53,113)
MEM="erk-accuracy-memory-electrodiffusion-holdout/"
CC="erk-accuracy-canonical-conditioning-empirical/"
TC="erk-accuracy-tree-conditioning-empirical/"
SP="erk-accuracy-scalar-minimax-profile/"
RV="erk-accuracy-scorecard-revalidation/"
R=None;PIN={}
def canonical(x):return (json.dumps(x,sort_keys=True,separators=(",",":"),allow_nan=False)+"\n").encode()
def source(k):
    p=R/k;PIN[k]=hashlib.sha256(p.read_bytes()).hexdigest();return p
def read(k):
    p=source(k);return json.load(gzip.open(p,"rt")if p.suffix==".gz"else p.open())
def configure(repo):
    global R,Q,cv,Max,Forward,abs_table,trees,size,fac,canon,low,high,Domain,catalog,S
    R=Path(repo).resolve()
    for s in (CC,TC,SP,"erk-accuracy-external-exact-high-orders/",RV):
        sys.path.insert(0,str(R/s))
    from tree_ad import Q,cv,Max,Forward,abs_table,trees,size,fac,canon,low,high
    from conditioning import Domain
    from catalog import catalog
    import revalidate as S
    S.configure(R);PIN.update(S.PIN)
    for k in (CC+"catalog.py",CC+"conditioning.py",TC+"tree_ad.py",SP+"scalar_profile.py","erk-accuracy-external-exact-high-orders/core.py",
              "erk-accuracy-external-exact-high-orders/algebra.py","erk-accuracy-feagin-exact-reconstruction/mixed.py",RV+"revalidate.py"):
        source(k)
    ctx.prec=448
def qpow(e):return Q(2)**int(e)
def sign(a):return (a>0)-(a<0)
def pow2floor(x):
    assert x>0
    e=int(x.numerator.bit_length()-x.denominator.bit_length())
    if x<qpow(e):e-=1
    assert qpow(e)<=x<qpow(e+1)
    return e
def dyadic_exp(q):
    d=int(Q(q).denominator)
    assert d&(d-1)==0
    return d.bit_length()-1
def dyadic_residue(x):
    n,d=int(Q(x).numerator),int(Q(x).denominator)
    a=(d&-d).bit_length()-1;b=d>>a
    if b==1:return Q(0)
    return Q((n*pow(2,-a,b))%b,b)
def isdyadic(x):
    d=int(Q(x).denominator);return d&(d-1)==0
def plus(u,v):return tuple(a+b for a,b in zip(u,v))
def scale(u,s):return tuple(s*a for a in u)
def neg(u):return scale(u,-1)
def sub(u,v):return plus(u,neg(v))
def repval(D,a):
    if D.kind=="rational":return a[0]
    return D.ring.evaluate(a,D.basis)
def components(D,T):
    A,b=T
    # Reverse AD H order: all b (including exact zeros), then nonzero A edges row-major.
    nz=lambda a:not D.zero_known(a)
    labels=[("b",i)for i in range(len(b))]+[("A",i,j)for i,row in enumerate(A)for j,a in enumerate(row)if nz(a)]
    raw=list(b)+[a for row in A for a in row if nz(a)]
    M=[];factors=[];scales=[]
    for a in raw:
        rep=(Q(a),)if D.kind=="rational"else tuple(map(Q,a))
        if not any(rep):
            M.append(rep);factors.append(cv(0)if D.kind=="algebra"else Q(0));scales.append(Q(0));continue
        if not any(rep[1:]):
            s=sign(rep[0]);e=pow2floor(abs(rep[0]))
        else:
            v=D.value(a)
            assert v>0 or v<0,("nonzero algebraic coefficient",a)
            s=1 if v>0 else -1
            v=abs(v);l,h=low(v),high(v);assert l>0
            e=pow2floor(l)
            assert h<qpow(e+1),("binade unresolved",a,l,h)
        c=Q(s)*qpow(e);m=scale(rep,1/c);z=repval(D,m)
        if D.kind=="algebra":
            assert z>0 and low(z)>=1-qpow(-400) and high(z)<2
        else:assert 1<=z<2
        M.append(m);factors.append(1/z);scales.append(c)
    return labels,M,factors,scales
def residue(m,q=None):
    p=dyadic_residue(m[0])if q is None else m[0]-qpow(1-q)*(m[0]//qpow(1-q))
    return (p,)+m[1:]
def groups(M,q=None):
    by=collections.defaultdict(list);ties=0
    for i,m in enumerate(M):
        if not any(m):continue
        a,b=residue(m,q),residue(neg(m),q)
        if not any(a):continue
        if a==b:
            # Exact half-grid tie: include RNE parity in orientation.
            assert q is not None and not any(m[1:]) and a[0]==qpow(-q)
            k=m[0]//qpow(1-q);eta=1 if k%2 else -1
            by[a].append((i,eta));ties+=1
        elif a<b:by[a].append((i,1))
        else:by[b].append((i,-1))
    out=[]
    for v in sorted(by.values(),key=lambda v:v[0][0]):
        # Normalize each class orientation to its first member.
        e=v[0][1];out.append(tuple((i,s*e)for i,s in v))
    return tuple(out),ties
def active(gr):return tuple(sorted(i for c in gr for i,s in c))
def eventual_threshold(M,gr):
    a=set(active(gr));q=2
    for i,m in enumerate(M):
        if i in a:continue
        assert not any(m[1:]) and isdyadic(m[0])
        q=max(q,dyadic_exp(m[0])+1)
    for c in gr:
        i0,_=c[0]
        for i,s in c:
            d=sub(M[i],scale(M[i0],s))
            assert not any(d[1:]) and isdyadic(d[0])
            # Even grid translation suffices; no use of unknown phases.
            q=max(q,dyadic_exp(d[0])+2)
    return q
def verify_groups(M,gr,delta,u):
    A=set(active(gr));count=0
    for i,d in enumerate(delta):
        if i not in A:
            assert not any(d),("zero exclusion",M[i],d)
            count+=1
    for c in gr:
        d0=delta[c[0][0]]
        assert any(d0)
        for i,s in c:
            assert delta[i]==scale(d0,s),("phase disagreement",i,s,delta[i],d0)
            count+=1
    return count
def qround(D,a,q):
    if D.kind=="rational":
        with G.context(precision=q,round=G.RoundToNearest):return Q(G.mpfr(a))
    return D.ring.dyadic_round(a,q)
def canonical_round_table(M,D,T,labels,scales,q,memory):
    A,b=T;Ar=tuple(tuple(qround(D,a,q)for a in row)for row in A);br=tuple(qround(D,a,q)for a in b)
    A1,b1=memory["rounded"][str(q)]
    assert Ar==tuple(tuple(map(Q,row))for row in A1)and br==tuple(map(Q,b1))
    delta=[]
    for i,(tag,*x) in enumerate(labels):
        r=br[x[0]]if tag=="b"else Ar[x[0]][x[1]]
        if scales[i]:
            v=(Q(r)/scales[i],)+(Q(0),)*(len(M[i])-1)
            delta.append(sub(v,M[i]))
        else:
            assert not r;delta.append(tuple(Q(0)for a in M[i]))
    return (Ar,br),delta
def summary_group(gr,ties,slots):
    n=len(active(gr));s=[len(c)for c in gr]
    return dict(active=n,classes=len(gr),removedExact=slots-n,merged=n-len(gr),tieMembers=ties,
                nontrivialClasses=sum(x>1 for x in s),maxClass=max(s,default=0))
def interval_flag(a,b):
    # Verify expected a <= b. For balls report true containment vs overlap.
    if high(a)<=low(b):return 1
    assert low(a)<=high(b),("bound",str(a),str(b))
    return 0
def outward(x,mode):
    with G.context(precision=128,round=mode):return str(Q(G.mpfr(Q(x))))
def enclosure(maximum,sqrt=False):
    l,h=maximum.l,maximum.h
    if sqrt:
        l=max(Q(0),low(cv(l).sqrt()));h=high(cv(h).sqrt())
    return [outward(l,G.RoundDown),outward(h,G.RoundUp)]
def mapmax():
    return {k:Max()for k in ("R1","R2sq","B1","B2sq","eventual1","eventual2sq")}
def mapfmt():
    return {k:Max()for k in ("active1","active2sq","group1","group2sq","phase","actual")}
def store_scores(d):
    return {k[:-2]if k.endswith("sq")else k:enclosure(v,k.endswith("sq"))for k,v in d.items()}
def minmax_group(z,gr,zero):
    return [sum((s*z[i]for i,s in c),zero)for c in gr]
def normpair(z,zero):
    return sum((abs(a)for a in z),zero),sum((a*a for a in z),zero)
def model(name,z,meta,memory,old,lim):
    D=Domain(z);T=z["table"];p=z["order"];L=min(p,lim)if lim else p
    lab,M,inv,scale0=components(D,T)
    slots=sum(bool(x)for x in scale0);gInf,ties=groups(M);assert not ties
    thresh=eventual_threshold(M,gInf)
    GQ={};TAB={};phase={};info={"eventual":{**summary_group(gInf,0,slots),"safeQ":thresh}};checks=collections.Counter()
    for q in FORMATS:
        gr,ties=groups(M,q);GQ[q]=gr
        A,delta=canonical_round_table(M,D,T,lab,scale0,q,memory);TAB[q]=A
        u=qpow(-q);checks["exactSlotRounding"]+=sum(len(r)for r in T[0])+len(T[1])
        checks["exactClassPhase"]+=verify_groups(M,gr,delta,u)
        if q>=thresh:checks["eventualClassPhase"]+=verify_groups(M,gInf,delta,u);assert gr==gInf
        # Each class representative Phase is actual delta mantissa/u, |phase|≤1.
        phase[q]=[repval(D,scale(delta[c[0][0]],1/u))for c in gr]
        for v in phase[q]:
            if isinstance(v,arb):assert low(abs(v))<=1
            else:assert abs(v)<=1
        info[str(q)]=summary_group(gr,ties,slots)
        if D.kind=="rational":
            # Complete class equivalence by absolute nonzero actual error.
            a=[abs(delta[c[0][0]][0])for c in gr];assert len(a)==len(set(a))
    Num=D.numbers(T);F=Forward(Num,L);BA=Forward(abs_table(Num),L)
    H={q:Forward(tab,L)for q,tab in TAB.items()}
    assert len(lab)==F.s+len(F.edges)
    zero=arb(0)if D.kind=="algebra"else Q(0)
    paid=[];first={q:None for q in FORMATS};zeros=[];ratio=[];exactmax={}
    masks={q:active(GQ[q])for q in FORMATS}
    # Distinct class partitions/active masks repeated across formats only
    # computed once per tree, then actual signed phases differ by format.
    classes=set(GQ.values())|{gInf};masks0=set(masks.values())
    for n in range(1,L+1):
        m=mapmax();fm={q:mapfmt()for q in FORMATS}
        ex={q:Q(0)for q in FORMATS};seen=0;zc={q:collections.Counter()for q in FORMATS}
        for tr in trees(n):
            t=canon(tr);tf=fac(t);w,_,h=F.response(t,True);seen+=1
            w=w*tf
            if isinstance(w,arb):assert w.contains(1)
            else:assert w==1
            h=[a*tf for a in h];x=[a*v for a,v in zip(h,inv)]
            a,b=normpair(h,zero);c,d=normpair(x,zero)
            for k,v in (("R1",a),("R2sq",b),("B1",c),("B2sq",d)):m[k].add(v,t)
            groupS={g:minmax_group(x,g,zero)for g in classes}
            groupN={g:normpair(v,zero)for g,v in groupS.items()}
            activeN={u:normpair([x[i]for i in u],zero)for u in masks0}
            e,f=groupN[gInf];m["eventual1"].add(e,t);m["eventual2sq"].add(f,t)
            mass=BA.weight(t)*tf
            for q,V in H.items():
                u=qpow(-q);g=GQ[q]
                aa,bb=activeN[masks[q]];gg,hh=groupN[g]
                phi=sum((a*b for a,b in zip(groupS[g],phase[q])),zero)
                real=(V.weight(t)*tf-1)/u
                rr=((1+u)**n-1-n*u)/u
                rem=mass*(cv(rr)if D.kind=="algebra"else rr)
                # Signed full-degree remainder, tighter than simply bounding |real|.
                checks["phaseBoundStrict"]+=interval_flag(abs(phi),gg)
                checks["phaseBoundTotal"]+=1
                dif=abs((cv(real)if D.kind=="algebra"else real)-phi)
                checks["remainderStrict"]+=interval_flag(dif,rem);checks["remainderTotal"]+=1
                checks["groupLeakageStrict"]+=interval_flag(abs(real),gg+rem);checks["groupLeakageTotal"]+=1
                checks["groupVsActiveStrict"]+=interval_flag(gg,aa);checks["groupVsActiveTotal"]+=1
                F0=fm[q]
                for k,v in (("active1",aa),("active2sq",bb),("group1",gg),("group2sq",hh),("phase",abs(phi)),("actual",abs(real))):F0[k].add(v,t)
                ex[q]=max(ex[q],abs(real))
                if high(gg)==0:
                    zc[q]["exactZeroGroup"]+=1
                    if real:
                        zc[q]["zeroGroupNonzeroActual"]+=1
                        if len(zeros)<32:zeros.append(dict(grade=n,q=q,tree=str(t),actual=str(abs(real))))
                    else:zc[q]["zeroGroupZeroActual"]+=1
                elif low(gg)<=0:zc[q]["unresolvedGroupZero"]+=1
                if not real:
                    zc[q]["actualZero"]+=1
                    if low(gg)>0:zc[q]["actualZeroPositiveGroup"]+=1
        if old:
            oo=old["raw"]["grades"][n-1]
            # Ordinary maximum and exact archived realized per-grade leakage.
            el,eh=map(Q,oo["relativeGradientMax"]);assert m["R1"].l<=eh and m["R1"].h>=el
            for q in (11,24,53):
                lo0,hi0=map(Q,oo["formats"][str(q)]["relativeMax"])
                assert lo0<=ex[q]<=hi0,(name,q,n,ex[q],lo0,hi0)
        for q in FORMATS:
            if first[q] is None and ex[q]>0:first[q]=n
        paid.append(dict(grade=n,trees=seen,**store_scores(m),formats={str(q):{**store_scores(fm[q]),"exactActual":str(ex[q]),"zeros":dict(zc[q])}for q in FORMATS}))
        if L>3 and p>=10:print(name,"grade",n,"trees",seen,flush=True)
    for q in FORMATS:
        F0=meta["format"][str(q)];k=first[q]
        assert k==F0["leadingGrade"] and k<=3
        r=Q(paid[k-1]["formats"][str(q)]["exactActual"])
        # For grades 1,2,3 all t! sigma(t) = n!, so prior conventional max matches.
        assert abs(float(r/math.factorial(k))/F0["leadingMagnitude"]-1)<1e-13
    F.clear();BA.clear()
    for v in H.values():v.clear()
    Domain.value.cache_clear()
    return dict(order=p,family=S.MS[name]["family"],kind=D.kind,sourceFamily=meta["sourceFamily"],stages=len(T[1]),
                groupType=z["group"],groups=info,grades=paid,firstGrade={str(q):v for q,v in first.items()},checks=dict(checks),zeroGroupExamples=zeros)

STATIC=("R1","R2","B1","B2","active1","active2","group1","group2")
def maximum(boxes):
    return [str(max(Q(v[i])for v in boxes))for i in (0,1)]
def vals(z,q,mode):
    if mode=="cum":g=z["grades"]
    elif mode=="leading":g=[z["grades"][z["firstGrade"][str(q)]-1]]
    else:
        k=int(mode)
        if k>len(z["grades"]):return None
        g=[z["grades"][k-1]]
    names=("R1","R2","B1","B2","eventual1","eventual2")
    out={n:maximum([x[n]for x in g])for n in names}
    for n in ("active1","active2","group1","group2","phase"):
        out[n]=maximum([x["formats"][str(q)][n]for x in g])
    a=max(Q(x["formats"][str(q)]["exactActual"])for x in g)
    out["actual"]=[str(a),str(a)]
    return out
def ivsign(a,b):
    l,h=map(Q,a);u,v=map(Q,b)
    if l>v:return 1,False
    if h<u:return -1,False
    return 0,not(l==h==u==v)
def mid(a):return float((Q(a[0])+Q(a[1]))/2)
def logratio(a,b):return math.log2(mid(a))-math.log2(mid(b))
def comparison(db,q,mode,extra=(),exclude=None,pick=None,onlyEligible=False):
    N=STATIC+extra;A={k:vals(z,q,mode)for k,z in db.items()}
    B=collections.defaultdict(list)
    for p in sorted({v["order"]for v in db.values()}):
        if pick is not None and p!=pick:continue
        keys=sorted(k for k,z in db.items()if z["order"]==p and A[k] is not None)
        for a,b in itertools.combinations(keys,2):
            x,y=db[a],db[b];F=tuple(sorted((x["family"],y["family"])))
            if F[0]==F[1]or(exclude and exclude in F):continue
            if mode=="leading"and x["firstGrade"][str(q)]!=y["firstGrade"][str(q)]:continue
            if onlyEligible and q<max(x["groups"]["eventual"]["safeQ"],y["groups"]["eventual"]["safeQ"]):continue
            v,w=A[a],A[b];dy,_=ivsign(v["actual"],w["actual"]);r=[];un=[]
            for n in N:
                dx,u=ivsign(v[n],w[n]);r.append((1+dx*dy)/2 if dy else None);un.append(int(u and dy!=0))
            good=all(Q(v[n][0])>0 and Q(w[n][0])>0 for n in ("actual",)+N)
            Y=logratio(v["actual"],w["actual"])if good else None
            sq=[(Y-logratio(v[n],w[n]))**2 for n in N]if good else [None]*len(N)
            B[(p,F)].append((Y*Y if good else None,sq,r,un,int(good),int(dy!=0)))
    if not B:return None
    def avg(v):
        u=[x for x in v if x is not None];return float(np.mean(u))if u else None
    # Equal orders, then distinct constructor pairs, then formula pairs.
    terms=collections.defaultdict(list);pairs=0;logn=0;rankn=0;over=[0]*len(N)
    for (p,F),v in B.items():
        terms[p].append((avg([x[0]for x in v]),[avg([x[1][j]for x in v])for j in range(len(N))],
             [avg([x[2][j]for x in v])for j in range(len(N))],avg([x[4]for x in v]),avg([x[5]for x in v])))
        pairs+=len(v);logn+=sum(x[4]for x in v);rankn+=sum(x[5]for x in v)
        for j in range(len(N)):over[j]+=sum(x[3][j]for x in v)
    C=[(avg([x[0]for x in v]),[avg([x[1][j]for x in v])for j in range(len(N))],
         [avg([x[2][j]for x in v])for j in range(len(N))],avg([x[3]for x in v]),avg([x[4]for x in v]))for v in terms.values()]
    den=avg([x[0]for x in C]);return dict(formulaPairs=pairs,positiveCommon=logn,rankPairs=rankn,familyOrderPairs=len(B),
        weightedLogCoverage=avg([x[3]for x in C]),weightedRankCoverage=avg([x[4]for x in C]),
        scores={n:dict(skill=1-avg([x[1][j]for x in C])/den if den and avg([x[1][j]for x in C])is not None else None,
                       rank=avg([x[2][j]for x in C]),rankUnresolved=over[j])for j,n in enumerate(N)})
def summarize(db):
    out={}
    for q in FORMATS:
        modes=["cum","leading",1,2,3]
        o={}
        for mode in modes:
            v=comparison(db,q,mode)
            if not v:continue
            o[str(mode)]={"common":v,"withActualPhase":comparison(db,q,mode,("phase",)),
                          "eventualEligible":comparison(db,q,mode,("eventual1","eventual2"),onlyEligible=True),
                          "perOrder":{str(p):comparison(db,q,mode,pick=p)for p in sorted({x["order"]for x in db.values()})}}
            if mode in ("cum","leading"):
                rr=[comparison(db,q,mode,exclude=f)for f in sorted({x["family"]for x in db.values()})]
                o[str(mode)]["wholeFamilyDeletionSkillRanges"]={n:[min(a),max(a)]if(a:=[z["scores"][n]["skill"]for z in rr if z and z["scores"][n]["skill"] is not None])else None for n in STATIC}
        out[str(q)]=o
    meta=collections.Counter();counts=collections.Counter();zeros=collections.Counter();ratio={}
    for z in db.values():
        meta[z["kind"]]+=1;counts.update(z["checks"])
        for r in z["grades"]:
            for q in FORMATS:zeros.update({str(q)+"/"+k:v for k,v in r["formats"][str(q)]["zeros"].items()})
    for q in FORMATS:
        v=[z["groups"][str(q)]for z in db.values()]
        a=[(mid(vals(z,q,"cum")["group1"])/mid(vals(z,q,"cum")["R1"]))for z in db.values()]
        b=[(mid(vals(z,q,"cum")["group2"])/mid(vals(z,q,"cum")["active2"]))for z in db.values()if mid(vals(z,q,"cum")["active2"])>0]
        ratio[str(q)]={"activeCoefficients":sum(x["active"]for x in v),"classes":sum(x["classes"]for x in v),
             "merged":sum(x["merged"]for x in v),"exactExcluded":sum(x["removedExact"]for x in v),"ties":sum(x["tieMembers"]for x in v),
             "group1OverRelative1":[float(min(a)),float(np.median(a)),float(max(a))],
             "group2OverActive2":[float(min(b)),float(np.median(b)),float(max(b))],
             "eventualEligibleMethods":sum(q>=z["groups"]["eventual"]["safeQ"]for z in db.values())}
    return dict(methods=len(db),kind=dict(meta),checks=dict(counts),zeros=dict(zeros),classes=ratio,comparison=out)
def main():
    a=argparse.ArgumentParser();a.add_argument("--repo",type=Path,required=True);a.add_argument("--limit",type=int)
    a.add_argument("--only",nargs="+");a.add_argument("--expected",type=Path);a.add_argument("--out",type=Path);a.add_argument("--verbose",action="store_true");arg=a.parse_args()
    configure(arg.repo)
    T,inp=catalog(R);PIN.update(inp)
    met={r["id"]:r for r in read(MEM+"methods.json")};tab={r["id"]:r for r in read(MEM+"format-tables.json.gz")}
    C=read(TC+"cq-scores.json.gz");assert len(met)==52
    db={};t=time.monotonic()
    for name in sorted(met):
        n=S.normalize_name(name)
        if n in S.EXACT_ALIAS:continue
        if arg.only and n not in arg.only:continue
        z=T[n];assert z["kind"]in("rational","algebra")and z["order"]==met[name]["order"]
        val=model(n,z,met[name],tab[name],C[n],arg.limit)
        db[n]=val
        print(n,"grades",len(val["grades"]),"safeQ",val["groups"]["eventual"]["safeQ"],"seconds",round(time.monotonic()-t,2),flush=True)
    if not arg.only:assert len(db)==51
    summary=summarize(db)
    result={"scope":"Exact grouped mantissa identities, normalized paid-tree gradients and realized coefficient leakage; no ODE solves.",
            "limit":arg.limit,"inputSHA256":PIN,"profiles":db,"summary":summary}
    raw=canonical(result);sha=hashlib.sha256(raw).hexdigest();gz=gzip.compress(raw,mtime=0)
    e=dict(rawSHA256=sha,rawBytes=len(raw),gzipBytes=len(gz),inputSHA256=PIN)
    if arg.out:arg.out.write_bytes(gz if arg.out.suffix==".gz"else raw)
    if arg.expected:assert json.loads(arg.expected.read_bytes())==e;print("EXPECTED PASS",flush=True)
    print("RECEIPT "+json.dumps(e,sort_keys=True,separators=(",",":")),flush=True)
    compact={k:v for k,v in summary.items()if k!="comparison"}
    compact["comparison"]={q:{k:{x:v[x]for x in ("common","withActualPhase","eventualEligible")}for k,v in a.items()if k in ("cum","leading")}for q,a in summary["comparison"].items()}
    if arg.verbose:print("RESULT "+raw.decode().strip(),flush=True)
    else:print("SUMMARY "+json.dumps(compact,sort_keys=True,separators=(",",":")),flush=True)
    return result
if __name__=="__main__":main()
