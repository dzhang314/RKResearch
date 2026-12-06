"""Exact relative first-variation polynomials and certified canonical reduction.

For general algebraic methods, coefficients are rigorously evaluated in
balls after exact affine stage reduction. No coefficient equality is inferred
from narrow overlapping intervals.
"""
import math
from functools import cache
from collections import defaultdict
import gmpy2 as g
from flint import arb,ctx,fmpq
from scalar_profile import Q,cv,endpoints

class Domain:
    def __init__(self,z):
        self.kind=z['kind'];self.ring=z['ring']
        self.zero=Q(0)if self.kind=='rational'else(self.ring.zero if self.kind=='algebra'else(Q(0),Q(0)))
        self.basis=self.ring.arb_basis()if self.ring else None
    def add(self,x,y):
        if self.kind=='rational':return x+y
        if self.kind=='algebra':return self.ring.add(x,y)
        return x[0]+y[0],x[1]+y[1]
    def sum(self,v):
        ans=self.zero
        for x in v:ans=self.add(ans,x)
        return ans
    def eq(self,x,y):
        if self.kind=='enclosure':return x[0]==x[1]==y[0]==y[1]
        return x==y
    @cache
    def value(self,x):
        if self.kind=='rational':return x
        if self.kind=='algebra':return self.ring.evaluate(x,self.basis)
        return cv(x[0]).union(cv(x[1]))
    def distinct(self,x,y):
        if self.kind=='rational':return x!=y
        if self.kind=='algebra':
            return not self.value(self.ring.sub(x,y)).contains(0)
        return x[0]>y[1]or y[0]>x[1]
    def zero_known(self,x):return self.eq(x,self.zero)
    def nonzero_known(self,x):return self.distinct(x,self.zero)
    def numbers(self,T):
        return tuple(tuple(self.value(a)for a in row)for row in T[0]),tuple(self.value(a)for a in T[1])

def quotient(D,T):
    A,b=T;classes=[];signatures=[];representatives=[];gidx=[];uncertain=[]
    for i,row in enumerate(A):
        h=len(classes);u=[D.zero]*h
        for j,a in enumerate(row):u[gidx[j]]=D.add(u[gidx[j]],a)
        candidates=[s+(D.zero,)*(h-len(s))for s in signatures]
        matches=[j for j,s in enumerate(candidates)if all(D.eq(x,y)for x,y in zip(s,u))]
        if matches:
            k=matches[0];classes[k].append(i);gidx.append(k)
        else:
            for j,s in enumerate(candidates):
                if not any(D.distinct(x,y)for x,y in zip(s,u)):uncertain.append((i,representatives[j]))
            classes.append([i]);representatives.append(i);signatures.append(tuple(u));gidx.append(h)
    R=tuple(signatures);c=tuple(D.sum(b[i]for i in block)for block in classes)
    # Exact quotient relation AP=P Abar, including cancelling intra-class edges.
    for i,row in enumerate(A):
        u=[D.zero]*len(R)
        for j,a in enumerate(row):u[gidx[j]]=D.add(u[gidx[j]],a)
        v=R[gidx[i]]+(D.zero,)*(len(R)-len(R[gidx[i]]))
        assert tuple(u)==v if i in representatives else all(D.eq(x,y)for x,y in zip(u,v))
    def live(pred):
        U={i for i,x in enumerate(c)if pred(x)}
        for i in reversed(range(len(c))):
            if i in U:
                U.update(j for j,x in enumerate(R[i])if pred(x))
        return U
    definite=live(D.nonzero_known);possible=live(lambda x:not D.zero_known(x))
    assert definite<=possible
    keep=sorted(possible);pruned=sorted(set(range(len(c)))-possible)
    RR=tuple(tuple(R[i][j]for j in keep[:k])for k,i in enumerate(keep));cc=tuple(c[i]for i in keep)
    for i in keep:
        assert all(D.zero_known(R[i][j])for j in pruned if j<i)
    return (RR,cc),{'classesOriginalIndices':classes,'prunedClassIndices':pruned,'unknownDistinctPairs':uncertain,
       'ambiguousLiveClasses':sorted(possible-definite),'canonicalCertified':not uncertain and possible==definite,
       'mergedStages':len(b)-len(c),'prunedStages':len(pruned),'stagesAfterReduction':len(cc)}

def zeros(x):return x.is_zero()if isinstance(x,arb)else x==0
def equal(x,y):
    return (x-y).contains(0)if isinstance(x,arb)or isinstance(y,arb)else x==y
def nonnegative(x):
    return x.upper()>=0 if isinstance(x,arb)else x>=0

def profile(T):
    A,b=T;s=len(b);interval=isinstance(b[0],arb)
    zero,one=(arb(0),arb(1))if interval else(Q(0),Q(1))
    # Forward stage polynomials P_i(z); backward output transfer Q_i(z).
    P=[]
    for i,row in enumerate(A):
        r=[zero]*(i+1);r[0]=one
        for j,a in enumerate(row):
            if zeros(a):continue
            for k,x in enumerate(P[j]):r[k+1]+=a*x
        P.append(tuple(r))
    H=[None]*s
    for i in range(s-1,-1,-1):
        r=[zero]*(s-i+1);r[1]=b[i]
        for j in range(i+1,s):
            a=A[j][i]
            if zeros(a):continue
            for k,x in enumerate(H[j]):
                if k+1<len(r):r[k+1]+=a*x
                else:assert zeros(x)or equal(x,zero)
        H[i]=tuple(r)
    R=[zero]*(s+1);R[0]=one;D=[zero]*(s+1);S=[zero]*(s+1)
    # Relative derivative for b_i is z b_i P_i.
    for i,w in enumerate(b):
        if not zeros(w):
            for k,a in enumerate(P[i]):
                t=w*a;R[k+1]+=t;D[k+1]+=abs(t);S[k+1]+=t
    # Relative derivative for a_ij is z a_ij H_i P_j.
    for i,row in enumerate(A):
        for j,a in enumerate(row):
            if zeros(a):continue
            t=[zero]*(s+1)
            for h,u in enumerate(H[i]):
                if zeros(u):continue
                for k,v in enumerate(P[j]):
                    d=h+k+1
                    if d<=s:t[d]+=a*u*v
                    else:assert zeros(u)or zeros(v)or equal(u*v,zero)
            for k,u in enumerate(t):D[k]+=abs(u);S[k]+=u
    v=[one]*s;W=[]
    for k in range(s):
        W.append(sum((abs(x)*y for x,y in zip(b,v)),zero))
        v=[sum((abs(a)*v[j]for j,a in enumerate(row)if not zeros(a)),zero)for row in A]
    for ell in range(1,s+1):
        assert equal(S[ell],ell*R[ell]),('homogeneity',ell)
        assert nonnegative(ell*W[ell-1]-D[ell]),('path bound',ell)
        assert nonnegative(D[ell]-abs(ell*R[ell])),('signed lower',ell)
    def trim(r):
        while len(r)>1 and zeros(r[-1]):r.pop()
        return r
    return trim(W),trim(D[1:]),trim(R)

def maxabs(v):
    v=list(v)
    if isinstance(v[0],arb):
        return max(abs(a).lower()for a in v).union(max(abs(a).upper()for a in v))
    return max(map(abs,v))

def scores(T, prof):
    A,b=T;W,D,R=prof;zero=arb(0)if isinstance(b[0],arb)else Q(0)
    return {'W1':sum(W,zero),'D1max':maxabs(D),'D1sum':sum(D,zero),
            'sumAbsB':sum(map(abs,b),zero),'maxA':maxabs([zero]+[a for row in A for a in row]),
            'stages':Q(len(b))}

def Qrne(x,q):
    with g.context(precision=q):return Q(g.mpfr(Q(x)))
def rounded_static(D,T,q):
    A,b=T
    if D.kind=='rational':
        R=tuple(tuple(Qrne(a,q)for a in row)for row in A);c=tuple(Qrne(x,q)for x in b)
    elif D.kind=='algebra':
        R=tuple(tuple(D.ring.dyadic_round(a,q)for a in row)for row in A);c=tuple(D.ring.dyadic_round(a,q)for a in b)
    else:
        def rd(a):
            L,H=(Qrne(x,q)for x in a)
            if L==H:return L
            # Existing min17 margin proof permits this single unresolved
            # tap's zero surrogate. K0 uses only whether a row is empty.
            assert L<=0<=H and max(abs(L),abs(H))<Q(1,10**190)
            return Q(0)
        R=tuple(tuple(rd(a)for a in row)for row in A);c=tuple(rd(x)for x in b)
    def power2(x):
        x=abs(x);n=int(x.numerator);d=int(x.denominator)
        return n and not n&(n-1)and not d&(d-1)
    out=Q(0);pre=Q(0)
    for i,w in enumerate(x for x in c if x):
        pre+=w
        if i:out+=pre*pre
        if not power2(w):out+=w*w
    pst=sum(w*w for row,w in zip(R,c)if any(row));b2=sum(w*w for w in c)
    return {'K0Squared':str(out+pst+b2),'sumAbsB':str(sum(map(abs,c))),'outputEnergySquared':str(out),'stageEnergySquared':str(pst),'storeEnergySquared':str(b2)}
