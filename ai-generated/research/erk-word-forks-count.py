from itertools import product
from functools import lru_cache
L=()
def C(t): return tuple(sorted((L,)+t))
def A(t): return (t,)
def times(u,t): return tuple(sorted(u+t))
def apply(W,t):
    for c in reversed(W): t=({'A':A,'C':C}[c])(t)
    return t
def words(t,k):
    return {apply(W,t) for n in range(k+1) for W in product("AC",repeat=n)}
def size(t): return 1+sum(map(size,t))
def forks(t):
    n=sum(map(bool,t))
    if n>2: return 999
    return (n==2)+sum(map(forks,t))
@lru_cache(None)
def alltrees(k):
    if k==1: return {L}
    return {tuple(sorted((a,)+b)) for j in range(1,k) for a in alltrees(j) for b in alltrees(k-j)}
U=A(A(L))
T=A(U)
g={apply("CCCC",L), apply("CC",U),C(T)}
h={op(x) for op in [C,A] for x in g}
sel8={apply(W,times(a,b)) for a,b,M in [(U,U,['','C','CC','CCC','CA','CAC','CAA']),(U,T,['','CA']),(T,T,['','C'])] for W in M}
sel9=words(times(U,U),4)|words(times(U,T),3)|words(times(T,T),2)
for g0 in g: sel9 |= words(times(U,A(g0)),1)|{times(T,A(g0))}
for h0 in h: sel9.add(times(U,A(h0)))
for p,sel,count in [(8,sel8,11),(9,sel9,71),(11,words(times(U,U),6),127)]:
    full=set().union(*(alltrees(k) for k in range(1,p+1)))
    line={t for t in full if forks(t)==0}
    one={t for t in full if forks(t)==1}
    assert len(sel)==count and sel<=one and line==words(L,p-1)
    print(f'p={p} word={len(line)} selected_forks={len(sel)} possible_forks={len(one)} full={len(full)} kept={len(sel|line)}')
p=10
c=A(L)
S=(U,T)
G3=S+(A(C(c)),)
G4=S+(A(C(C(c))),A(C(U)),A(T),times(U,U))
G5=S+tuple(A(w) for w in sorted(g))
from itertools import combinations_with_replacement
extra=set()
for grp in [G3,G4,G5]:
    local=set()
    for u,v in combinations_with_replacement(grp,2):
        if u==v==U or size(u)+size(v)>11: continue
        base=times(u,v)
        left={base}|{C(t) for t in words(base,9-size(base))}
        local.update(left)
    print('group count',len(local))
    extra.update(local)
linear=words(L,p-1)
fork=words(times(U,U),p-5)
selected=linear|fork|extra
full=set().union(*(alltrees(k) for k in range(1,p+1)))
print(f'p=10 words={len(linear)} fork_base={len(fork)} extra={len(extra)} kept={len(selected)} out of {len(full)}')
assert len(selected)==717 and selected <= full
reduced=set()
for grp in [G3,G4[:-1],G5]:
    local=set()
    for u,v in combinations_with_replacement(grp,2):
        if u==v==U or size(u)+size(v)>11: continue
        base=times(u,v)
        left={base}|{C(t) for t in words(base,9-size(base))}
        local.update(left)
    print("reduced group count",len(local))
    reduced.update(local)
cubic={apply(w,times(U,times(U,U))) for w in ('','CCC','CA','CAC','CAA')}
kept=linear|fork|reduced|cubic
assert len(extra-reduced)==20 and len(reduced)==122 and len(cubic)==5 and cubic <= (extra-reduced)
assert kept<=full and len(kept)==702
assert all(forks(t)==1 for t in (reduced|fork)) and all(forks(t)>2 for t in cubic)
print(f'p=10 words={len(linear)} fork_base={len(fork)} quadratic_extra={len(reduced)} cubic={len(cubic)} kept={len(kept)} out of {len(full)}')
