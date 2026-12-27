"""Shared rooted-tree metadata, elementary weights and Hilbert lower bound."""
from collections import Counter,defaultdict
import math

def tree_data(limit):
    T={1:[()]}; size={():1}; fact={():1}; sig={():1}; arity={():1}
    for n in range(2,limit+1):
        bank=[t for j in range(1,n) for t in T[j]]
        def forests(k,start=0):
            if k==0:yield ();return
            for i in range(start,len(bank)):
                t=bank[i]
                if size[t]<=k:
                    for f in forests(k-size[t],i):yield (t,)+f
        T[n]=list(forests(n-1))
        for t in T[n]:
            size[t]=n;fact[t]=n*math.prod(fact[u] for u in t)
            sig[t]=math.prod(sig[u] for u in t)*math.prod(math.factorial(m) for m in Counter(t).values())
            arity[t]=math.factorial(len(t))*math.prod(arity[u] for u in t)
    return T,fact,sig,arity

def defects(A,b,T,fact,Q):
    V={():[Q(1)]*len(b)}
    for k in range(2,max(T)+1):
        for t in T[k]:
            V[t]=[math.prod(v) for v in zip(*[[sum(a*v for a,v in zip(row,V[u])) for row in A] for u in t])]
    return {t:sum(a*v for a,v in zip(b,V[t]))-Q(1)/Q(fact[t]) for t in T[max(T)]}

def hilbert_groups(e,sig,arity,Q):
    M=defaultdict(Q)
    for t,v in e.items():M[len(t)]+=v*v*Q(sig[t])/Q(arity[t])
    return M
