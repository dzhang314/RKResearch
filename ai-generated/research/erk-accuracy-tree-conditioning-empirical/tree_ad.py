"""Sparse exact integer / Arb reverse AD on shared rooted-subtree DAGs."""
import math
from functools import cache
from collections import Counter
import gmpy2 as g
from flint import arb,ctx,fmpq
from scalar_profile import Q,cv,endpoints
from core import trees,size,fac,sym

@cache
def canon(t):return tuple(sorted(map(canon,t)))
@cache
def subtree_order(t):
    u={t}
    for v in t:u.update(subtree_order(v))
    return tuple(sorted(u,key=lambda x:(size(x),x),reverse=True))

def spines(p):
    """The two polynomial-size spine families of the canonical theorem."""
    def extend(t,k):
        for _ in range(k):t=(t,)
        return t
    def leaves(t,k):return tuple(sorted(t+((),)*k))
    return {t for r in range(p)for j in range(p-r)for k in range(p-r-j)
            for t in (extend(leaves(extend((),k),j),r),leaves(extend(leaves((),j),k),r))}

def nonzero(x):return not x.is_zero()if isinstance(x,arb)else bool(x)
def ball(x):return x if isinstance(x,arb)else cv(x)
def sub(x,y):return ball(x)-ball(y)if isinstance(x,arb)or isinstance(y,arb)else x-y
def add(x,y):return ball(x)+ball(y)if isinstance(x,arb)or isinstance(y,arb)else x+y
def same(x,y):
    d=sub(x,y);return d.is_finite() and d.contains(0)if isinstance(d,arb)else d==0
def low(x):return Q(str(x.lower().fmpq()))if isinstance(x,arb)else Q(x)
def high(x):return Q(str(x.upper().fmpq()))if isinstance(x,arb)else Q(x)
def widen(a,b):return cv(a).union(cv(b))

class Max:
    """Exact endpoints for the maximum of nonnegative enclosed quantities."""
    __slots__=('l','h','witness')
    def __init__(self):self.l=Q(0);self.h=Q(0);self.witness=None
    def add(self,x,t=None):
        l,h=max(Q(0),low(x)),max(Q(0),high(x))
        if l>self.l:self.l=l;self.witness=t
        self.h=max(self.h,h)
    def store(self):return [str(self.l),str(self.h)]

class Forward:
    def __init__(self,T,limit):
        A,b=T;self.limit=limit;self.s=len(b);self.interval=isinstance(b[0],arb)
        if self.interval:
            self.zero=arb(0);self.one=arb(1);self.den=g.mpz(1);self.A=A;self.b=b
        else:
            self.zero=g.mpz(0);self.one=g.mpz(1)
            self.den=g.lcm(*(Q(a).denominator for row in A+(b,)for a in row))
            self.A=tuple(tuple(g.mpz(a*self.den)for a in row)for row in A);self.b=tuple(g.mpz(a*self.den)for a in b)
        R=[];E=[]
        for row in self.A:
            z=[]
            for j,a in enumerate(row):
                if nonzero(a):z.append((j,len(E),a));E.append(a)
            R.append(tuple(z))
        self.rows=tuple(R);self.edges=tuple(E)
        self.phis={(): (self.one,)*self.s};self.exts={};self.ps={}
        self.denpow=[self.den**n for n in range(limit+2)]
    def phi(self,t):
        if t not in self.phis:
            v=tuple(math.prod(z,start=self.one)for z in zip(*(self.ext(u)for u in t)))
            if size(t)<=self.limit:self.phis[t]=v
            return v
        return self.phis[t]
    def ext(self,t):
        if t not in self.exts:
            v=self.phi(t);self.exts[t]=tuple(sum((a*v[j]for j,k,a in row),self.zero)for row in self.rows)
        return self.exts[t]
    def partials(self,t):
        if t not in self.ps:
            C=Counter(t);E={u:self.ext(u)for u in C};ans=[]
            # Sum repeated occurrences of the same child before reverse.
            for u,m in sorted(C.items()):
                z=tuple(m*math.prod((E[v][i] for v,k in C.items() for _ in range(k-(v==u))),start=self.one)for i in range(self.s))
                ans.append((u,z))
            if size(t)<=self.limit:self.ps[t]=tuple(ans)
            return tuple(ans)
        return self.ps[t]
    def value(self,x,n):return x if self.interval else Q(x,self.denpow[n])
    def weight(self,t):
        return self.value(sum((a*v for a,v in zip(self.b,self.phi(t))),self.zero),size(t))
    def response(self,t,gradient=False):
        """Relative derivatives accumulated over equal parameter indices,
        irrespective of the number of tree occurrences."""
        p=self.phi(t);n=size(t);W=sum((a*v for a,v in zip(self.b,p)),self.zero)
        # Only nonzero coefficients can have nonzero relative derivatives.
        G=[self.zero]*len(self.edges);adj={t:list(self.b)}
        for u in subtree_order(t):
            if not u or u not in adj:continue
            lam=adj[u]
            if not any(map(nonzero,lam)):continue
            for v,D in self.partials(u):
                z=adj.setdefault(v,[self.zero]*self.s);pv=self.phi(v)
                for i,(a,c) in enumerate(zip(lam,D)):
                    if not nonzero(a)or not nonzero(c):continue
                    mu=a*c
                    for j,k,e in self.rows[i]:
                        if nonzero(pv[j]):G[k]+=mu*pv[j]
                        z[j]+=mu*e
        H=[a*v for a,v in zip(self.b,p)]+[a*v for a,v in zip(self.edges,G)]
        assert same(sum(H,self.zero),n*W),('homogeneity',t)
        w=self.value(W,n);D=self.value(sum(map(abs,H),self.zero),n)
        if gradient:return w,D,list(map(lambda z:self.value(z,n),H))
        return w,D
    def clear(self):self.phis.clear();self.exts.clear();self.ps.clear()

def abs_table(T):return tuple(tuple(map(abs,row))for row in T[0]),tuple(map(abs,T[1]))

def max_cumulative(rows,field,p):
    a=[list(map(Q,r[field]))for r in rows if r['grade']<=p]
    return [str(max([Q(1)]+[v[i]for v in a]))for i in (0,1)]

def actual_round(D,T,q):
    """Round exact rational/algebraic coefficients; keep unresolved interval
    endpoints, rather than asserting the tiny min17 tap is zero."""
    A,b=T;unknown=[]
    if D.kind=='rational':
        def rd(a):
            with g.context(precision=q):return Q(g.mpfr(a))
        return tuple(tuple(rd(a)for a in row)for row in A),tuple(rd(a)for a in b),unknown
    if D.kind=='algebra':
        return tuple(tuple(D.ring.dyadic_round(a,q)for a in row)for row in A),tuple(D.ring.dyadic_round(a,q)for a in b),unknown
    def rd2(a):
        with g.context(precision=q):return tuple(Q(g.mpfr(x))for x in a)
    R=tuple(tuple(rd2(a)for a in row)for row in A);c=tuple(rd2(a)for a in b)
    for i,row in enumerate(R+(c,)):
        for j,a in enumerate(row):
            if a[0]!=a[1]:unknown.append((i,j,list(map(str,a))))
    if not unknown:return tuple(tuple(a[0]for a in row)for row in R),tuple(a[0]for a in c),unknown
    def cv2(a):return widen(*a)
    return tuple(tuple(cv2(a)for a in row)for row in R),tuple(cv2(a)for a in c),unknown

def grade_profile(T,p,rounded=None,chainW=None,label='',progress=False):
    """Complete G_n, restricted spine, conventional row norm, and realized
    RNE perturbation maxima through p+1; q p+1 is principal sensitivity,
    not a new order condition."""
    L=p+1;F=Forward(T,p);B=Forward(abs_table(T),p)
    formats={}if rounded is None else {q:Forward(U,p)for q,U in rounded.items()}
    S=spines(L);C=();rows=[];counts={'boundStrictOrExact':0,'boundOverlap':0,'ordinaryConditionsChecked':0}
    for n in range(1,L+1):
        G=Max();GS=Max();CV=Max();AB=Max();cm=F.zero;M={q:{'relativeMax':Max(),'conventionalMax':Max(),'relativeUtilization':Max(),'conventionalL1':U.zero}for q,U in formats.items()}
        seen=0;sp=0;U0={q:Q(2)**(-q)for q in formats}
        rem={q:((1+u)**n-1-n*u)/u for q,u in U0.items()}
        for tr in trees(n):
            t=canon(tr);w,d=F.response(t);a=B.weight(t);tf=fac(t);sf=sym(t);seen+=1
            rr=d*tf;G.add(rr,t);CV.add(d/sf,t);AB.add(a*tf,t)
            cm=cm+d/sf
            if n<=p:
                assert same(w*tf,Q(1)),('order',label,n,t)
                counts['ordinaryConditionsChecked']+=1
            if t in S:GS.add(rr,t);sp+=1
            if t==C and chainW is not None:
                lo,hi=map(Q,chainW[n-1])if n<=len(chainW)else(Q(0),Q(0))
                assert low(d)<=hi and high(d)>=lo,('chain D1',label,n)
            if formats:
                first=rr;absw=a*tf
                for q,V in formats.items():
                    z=V.weight(t)
                    if n<=p:
                        rel=abs(sub(z*tf,Q(1)))/ball(U0[q])if isinstance(z,arb)else abs(z*tf-1)/U0[q]
                        conv=rel/(tf*sf)
                    else:
                        zz=sub(z,w);rel=abs(zz)*tf/(ball(U0[q])if isinstance(zz,arb)else U0[q])
                        conv=rel/(tf*sf)
                    y=M[q];y['relativeMax'].add(rel,t);y['conventionalMax'].add(conv,t);y['conventionalL1']=add(y['conventionalL1'],conv)
                    if low(first)>0:
                        r=ball(rel)/ball(first)if isinstance(rel,arb)or isinstance(first,arb)else rel/first
                        y['relativeUtilization'].add(r,t)
                    bnd=ball(first)+ball(rem[q])*ball(absw)if isinstance(first,arb)else first+rem[q]*absw
                    if high(rel)<=low(bnd):counts['boundStrictOrExact']+=1
                    else:
                        assert low(rel)<=high(bnd),('finite perturbation bound',label,q,n,t)
                        counts['boundOverlap']+=1
        R={'grade':n,'trees':seen,'spineTrees':sp,'relativeGradientMax':G.store(),'relativeSpineMax':GS.store(),
           'conventionalGradientMax':CV.store(),'conventionalGradientL1':list(endpoints(cm)),
           'absoluteTreeMassMax':AB.store(),'relativeMaxWitness':str(G.witness),'spineMaxWitness':str(GS.witness),
           'formats':{}}
        for q,V in M.items():
            R['formats'][str(q)]={k:(v.store()if isinstance(v,Max)else list(endpoints(v)))for k,v in V.items()}
        rows.append(R);C=(C,)
        if progress:print(label,'grade',n,seen,sp,'G=',float(G.l),flush=True)
    F.clear();B.clear()
    for V in formats.values():V.clear()
    subtree_order.cache_clear()
    return {'grades':rows,'fullCp':max_cumulative(rows,'relativeGradientMax',p),'fullCp1':max_cumulative(rows,'relativeGradientMax',p+1),
            'spineCp':max_cumulative(rows,'relativeSpineMax',p),'spineCp1':max_cumulative(rows,'relativeSpineMax',p+1),
            'fullC3':max_cumulative(rows,'relativeGradientMax',min(3,p)),
            'finiteBoundReplay':counts}
