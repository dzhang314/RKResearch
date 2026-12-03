"""Two independent exact tree catalogues on the literal strict 19 rows."""
from functools import lru_cache
from math import prod
import json
from build import F, Z, O, HERE, dot, assemble, literal_data

L=json.loads((HERE/"literal.json").read_text())
A=[[F(*q) for q in r] for r in L["A"]]
b=[F(*w) for w in L["weights"]]
_,B,Ba,*_=literal_data()
A0,b0=assemble(B,Ba,False)
assert b==b0
assert [sum(r)for r in A]==[sum(r)for r in A0]
assert [len(r)for r in A]==list(range(19))

@lru_cache(None)
def size(t):
    return 1+sum(map(size,t))

@lru_cache(None)
def gamma(t):
    return size(t)*prod(map(gamma,t))

def graft_at_a_node(t):
    yield tuple(sorted(((),)+t))
    for j,u in enumerate(t):
        for p in graft_at_a_node(u):
            yield tuple(sorted(t[:j]+(p,)+t[j+1:]))

def graft(n):
    T=[(),((),)]
    for _ in range(2,n+1):
        T.append(tuple(sorted({u for t in T[-1]for u in graft_at_a_node(t)})))
    return T

def multisets(n):
    T=[(),((),)]
    def part(P,left,start):
        if not left:
            yield ()
        for j in range(start,len(P)):
            w=size(P[j])
            if w>left:
                break
            for r in part(P,left-w,j):
                yield (P[j],)+r
    for d in range(2,n+1):
        P=[v for L in T[1:]for v in L]
        T.append(tuple(sorted(tuple(sorted(t))for t in part(P,d-1,0))))
    return T

def eval_original(M):
    @lru_cache(None)
    def visit(t):
        forest=list(map(visit,t))
        return [prod((dot(row,v) for v in forest),start=O)for row in M]
    return visit

def eval_normalized(M):
    @lru_cache(None)
    def visit(t):
        child=[(size(u),visit(u))for u in t]
        return [prod((n*sum(a*x for a,x in zip(r,v))for n,v in child),start=O)for r in M]
    return visit

def check(T, E, nominal, tag):
    now,erased=E(A),E(A0)
    assert [len(L)for L in T[1:]]==[1,1,2,4,9,20,48,115,286,719,1842]
    cnt=0
    for n in range(1,12):
        bad=[]
        change=[]
        for t in T[n]:
            a0=dot(b,now(t))*nominal(t)
            a1=dot(b,erased(t))*nominal(t)
            err=a0-O/gamma(t)
            if err:bad.append((t,err))
            if a0!=a1:change.append((t,a0-a1))
        if n<=10:
            assert not bad
            cnt+=len(T[n])
        if n<=9:
            assert not change
        if n==10:
            assert len(change)==260
            t,d=change[0]
            assert t==((),(),(),((),(),(),(),()))
            assert d.within("222264/1000000000","222266/1000000000")
        if n==11:
            assert len(bad)==1465 and len(change)==1064
            t,d=bad[0]
            assert t==((),(),(),(),((),(),(),(),()))
            assert d.within("-1825913/1000000000","-1825911/1000000000")
    assert cnt==1205
    print(tag+": 1205 exact through ten; 1465 separate size-eleven failures")
    print(tag+": first size-eleven defect in (-.001825913,-.001825911)")
    print(tag+": 260 changed size-ten elementary weights, first in (.000222264,.000222266)")

if __name__=="__main__":
    check(graft(11),eval_original,lambda t:O,"leaf graft / literal elementary weights")
    check(multisets(11),eval_normalized,lambda t:F(size(t))/gamma(t),
          "separate multiset / normalized recurrence")
