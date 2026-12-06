"""Exact adjacent-float consistency repair by a binary carry dynamic program."""
from collections import defaultdict
import gmpy2 as g
from flint import arb,ctx
from scalar_profile import Q
def rn(x,q,mode=g.RoundToNearest):
    with g.context(precision=q,round=mode):return Q(g.mpfr(Q(x)))
def exponent(x):
    x=Q(x);assert x>0
    a,b=int(x.numerator),int(x.denominator)
    assert a&(a-1)==0 and b&(b-1)==0,('nonbinary spacing',x)
    return a.bit_length()-b.bit_length()
def endpoints(x):
    return tuple(Q(str(v.fmpq()))for v in (x.lower(),x.upper()))
def relative_cost(y,l,h,u):
    if l==h==0:assert y==0;return Q(0),Q(0)
    assert l*h>0
    x=[abs(y/t-1)/u for t in (l,h)]
    return (Q(0)if l<=y<=h else min(x),max(x))
def bracket(D,a,q):
    """Exact coefficient, or an interval proving both directed neighbors.
    In an unresolved boundary case keep the certified RNE value fixed.
    Such cases do not establish global completeness of the bracket search."""
    u=Q(2)**(-q)
    if D.kind=='rational':l=h=Q(a);exact=True
    elif D.kind=='algebra'and not any(a[1:]):l=h=Q(a[0]);exact=True
    elif D.kind=='enclosure':l,h=map(Q,a);exact=l==h
    else:l,h=endpoints(D.value(a));exact=l==h
    def brackets(l,h):
        L=tuple(rn(x,q,g.RoundDown)for x in (l,h));H=tuple(rn(x,q,g.RoundUp)for x in (l,h));V=tuple(rn(x,q)for x in (l,h))
        return L,H,V
    L,H,V=brackets(l,h)
    if D.kind=='algebra'and (L[0]!=L[1]or H[0]!=H[1]or V[0]!=V[1]):
        prec=ctx.prec
        try:
            for p in (max(640,prec*2),max(1280,prec*4),max(2560,prec*8)):
                ctx.prec=p;l,h=endpoints(D.ring.evaluate(a,D.ring.arb_basis()));L,H,V=brackets(l,h)
                if L[0]==L[1]and H[0]==H[1]and V[0]==V[1]:break
        finally:ctx.prec=prec
    assert V[0]==V[1],('unresolved nearest weight',D.kind,q)
    near=V[0];complete=L[0]==L[1]and H[0]==H[1]
    vals=sorted(set((L[0],H[0])if complete else(near,)))
    assert near in vals
    if len(vals)==2:exponent(vals[1]-vals[0])
    C=[relative_cost(y,l,h,u)for y in vals]
    # Each true adjacent choice is no more than one full binade spacing
    # away, hence at most two unit roundoffs in relative error.
    assert all(v[1]<=2 for v in C)
    return {'choices':vals,'cost':C,'nearest':near,'complete':complete,'exact':exact,'sourceInterval':(l,h)}

def carries(options,allowed):
    """Choose from allowed adjacent values with exact sum1 and fewest
    deviations from nearest individual rounding. All arithmetic is exact."""
    N=len(options);base=[];groups=defaultdict(list);fixed=0
    for i,(d,good) in enumerate(zip(options,allowed)):
        valid=[d['choices'][j]for j in good]
        if not valid:return None
        if len(valid)==1:
            base.append(valid[0]);fixed+=valid[0]!=d['nearest'];continue
        lo,hi=valid;assert lo<hi and len(valid)==2
        base.append(lo);fixed+=lo!=d['nearest']
        diff=(hi!=d['nearest'])-(lo!=d['nearest'])
        groups[exponent(hi-lo)].append((diff,i))
    target=1-sum(base)
    if not groups:return (fixed,tuple(base))if not target else None
    if target<0 or target>sum((Q(2)**k*len(v)for k,v in groups.items()),Q(0)):return None
    emin,emax=min(groups),max(groups);T=target/Q(2)**emin
    if T.denominator!=1:return None
    states={int(T):(fixed,())}
    for k in range(emin,emax+1):
        g0=sorted(groups.get(k,[]));d=[0];ix=[()]
        for cost,i in g0:d.append(d[-1]+cost);ix.append((*ix[-1],i))
        next={}
        for v,(cost,chosen) in states.items():
            for m in range(v%2,min(v,len(g0))+1,2):
                t=(v-m)//2;z=(cost+d[m],tuple(sorted(chosen+ix[m])))
                if t not in next or z<next[t]:next[t]=z
        states=next
        if not states:return None
    if 0 not in states:return None
    n,chosen=states[0]
    for i in chosen:base[i]=options[i]['choices'][-1]
    assert sum(base)==1 and sum(x!=y['nearest']for x,y in zip(base,options))==n
    return n,tuple(base)
def optimize(options,end):
    """Minimum max cost using one selected endpoint of each cost interval."""
    th=sorted({c[end]for d in options for c in d['cost']})
    def test(t):return carries(options,[[j for j,c in enumerate(d['cost'])if c[end]<=t]for d in options])
    if test(th[-1])is None:return None
    lo,hi=0,len(th)-1
    while lo<hi:
        m=(lo+hi)//2
        if test(th[m])is None:lo=m+1
        else:hi=m
    v=test(th[lo]);assert v is not None
    return th[lo],v
def balance(options):
    near=tuple(d['nearest']for d in options);complete=all(d['complete']for d in options)
    lo=optimize(options,0);hi=optimize(options,1)
    assert (lo is None)==(hi is None)
    nearCosts=[d['cost'][d['choices'].index(d['nearest'])]for d in options]
    raw={'nearest':list(map(str,near)),'nearestConsistencyResidual':str(sum(near)-1),
         'nearestMaxNormalizedRelativeError':[str(max(x[i]for x in nearCosts))for i in (0,1)],
         'bracketComplete':complete,'fixedUnresolvedIndices':[i for i,d in enumerate(options)if not d['complete']]}
    if hi is None:return {**raw,'feasible':False,'certifiedInfeasible':complete}
    low,(n,b)=hi;assert lo[0]<=low
    c=[d['cost'][d['choices'].index(x)]for d,x in zip(options,b)]
    assert max(v[1]for v in c)==low
    if sum(near)==1:assert b==near and n==0
    return {**raw,'feasible':True,'certifiedInfeasible':False,'balanced':list(map(str,b)),
            'flips':n,'minimaxCostBounds':[str(lo[0]),str(low)],'actualSelectedCostBounds':[str(max(v[i]for v in c))for i in (0,1)]}

def v2(x):
    x=Q(x);assert x>0
    a,b=int(x.numerator),int(x.denominator);assert b&(b-1)==0
    return (a&-a).bit_length()-b.bit_length()

def neighbors(d,q,budget):
    """Enumerate all representable candidates with possible cost <= budget.
    The cost interval is exact, even for an isolated algebraic source."""
    l,h=d['sourceInterval'];u=Q(2)**(-q);near=d['nearest']
    if l==h==0:return {**d,'complete':True}
    z={near:relative_cost(near,l,h,u)}
    for up in (False,True):
        x=near
        with g.context(precision=q):
            while True:
                y=Q((g.next_above if up else g.next_below)(g.mpfr(x)))
                assert y!=x and y*l>0
                c=relative_cost(y,l,h,u)
                if c[0]>budget:break
                z[y]=c;x=y
    vals=sorted(z)
    assert all(y in vals for y in d['choices']if d['cost'][d['choices'].index(y)][0]<=budget)
    return {**d,'choices':vals,'cost':[z[y]for y in vals],'complete':True}

def general_carries(options,allowed,choose=False):
    """Dyadic multi-choice subset-sum; group at each variable's finest
    spacing and carry across exponents. Boolean bitsets for threshold
    feasibility and exact minimum flip count for the final assignment."""
    base=[];G=defaultdict(list);fixed=0;total=Q(0)
    for i,(d,good) in enumerate(zip(options,allowed)):
        vals=[d['choices'][j]for j in good]
        if not vals:return None
        lo=vals[0];base.append(lo)
        if len(vals)==1:
            fixed+=lo!=d['nearest'];continue
        k=min(v2(y-lo)for y in vals[1:]);u=Q(2)**k
        row=[]
        for y in vals:
            a=(y-lo)/u;assert a.denominator==1
            row.append((int(a),int(y!=d['nearest']),y))
        G[k].append((i,row));total+=vals[-1]-lo
    delta=1-sum(base)
    if not G:return (fixed,tuple(base))if not delta else None
    if delta<0 or delta>total:return None
    emin,emax=min(G),max(G);B=delta/Q(2)**emin
    if B.denominator!=1:return None
    if choose:states={int(B):(fixed,())}
    else:states={int(B)}
    for k in range(emin,emax+1):
        g0=G.get(k,[])
        if choose:
            D={0:(0,())}
            for i,row in g0:
                Z={}
                for s,(c,v) in D.items():
                    for m,w,y in row:
                        a=s+m;b=(c+w,(*v,(i,y)))
                        if a not in Z or b<Z[a]:Z[a]=b
                D=Z
            sums=[[],[]]
            for m,z in sorted(D.items()):sums[m%2].append((m,z))
            nxt={}
            for t,(a,b) in states.items():
                for m,(c,d) in sums[t%2]:
                    if m>t:break
                    v=(t-m)//2;z=(a+c,tuple(sorted(b+d)))
                    if v not in nxt or z<nxt[v]:nxt[v]=z
        else:
            bits=1
            for i,row in g0:
                z=0
                for m,c,y in row:z|=bits<<m
                bits=z
            sums=[[],[]]
            while bits:
                m=(bits&-bits).bit_length()-1;bits&=bits-1;sums[m%2].append(m)
            nxt=set()
            for t in states:
                for m in sums[t%2]:
                    if m>t:break
                    nxt.add((t-m)//2)
        states=nxt
        if not states:return None
    if 0 not in states:return None
    if not choose:return True
    n,chosen=states[0]
    for i,y in chosen:base[i]=y
    assert sum(base)==1 and sum(x!=d['nearest']for x,d in zip(base,options))==n
    return n,tuple(base)

def general_optimize(options,end,budget):
    th=sorted({c[end]for d in options for c in d['cost']if c[end]<=budget})
    if not th:return None
    def test(t,pick=False):return general_carries(options,[[j for j,c in enumerate(d['cost'])if c[end]<=t]for d in options],choose=pick)
    if test(th[-1])is None:return None
    lo,hi=0,len(th)-1
    while lo<hi:
        m=(lo+hi)//2
        if test(th[m])is None:lo=m+1
        else:hi=m
    z=test(th[lo],pick=True);assert z is not None
    return th[lo],z

def multineighbor(options,q,budgets=(2,4,8,16,32,64)):
    """Global minmax normalized relative error, certified whenever a
    feasible optimum upper bound lies inside the exhaustive radius."""
    near=tuple(d['nearest']for d in options)
    if sum(near)==1:
        c=[d['cost'][d['choices'].index(y)]for d,y in zip(options,near)]
        x=[str(max(v[i]for v in c))for i in (0,1)]
        return {'feasible':True,'balanced':list(map(str,near)),'flips':0,'minimaxCostBounds':x,
                'actualSelectedCostBounds':x,'searchRadius':0,'globalWithinAllRepresentables':True}
    for B in budgets:
        op=[neighbors(d,q,Q(B))for d in options]
        lo=general_optimize(op,0,Q(B));hi=general_optimize(op,1,Q(B))
        if hi is None:
            continue
        assert lo is not None and lo[0]<=hi[0]
        a,(n,v)=hi;c=[d['cost'][d['choices'].index(y)]for d,y in zip(op,v)]
        assert max(x[1]for x in c)==a
        return {'feasible':True,'balanced':list(map(str,v)),'flips':n,'minimaxCostBounds':[str(lo[0]),str(a)],
                'actualSelectedCostBounds':[str(max(x[i]for x in c))for i in (0,1)],
                'searchRadius':B,'globalWithinAllRepresentables':True,'maxCandidatesPerWeight':max(len(d['choices'])for d in op)}
    return {'feasible':False,'searchRadius':budgets[-1],'certifiedNoSolutionWithinRadius':lo is None,
            'globalWithinAllRepresentables':False}
