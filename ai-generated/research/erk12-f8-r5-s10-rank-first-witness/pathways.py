"""Exact rational census of every original through-11 source pathway."""
from collections import Counter
from fractions import Fraction as Q
from front import V,profile
A,D,rho=profile(None)
def shifted_difference(t,u,leaf=False):
    x=rho(t);target=V.prim(x)
    if leaf:target=[Q(0)]+target
    target=target[:8]+[Q(0)]*max(0,8-len(target))
    h=[a-b for a,b in zip(rho(u),target,strict=True)]
    assert all(not V.at(h,x)for x in [Q(0),Q(1,2),Q(1)])
    assert all(not x for x in h[(V.size(u)):])
    return h
for t in V.levels[4]:
    shifted_difference(t,(t,))
    shifted_difference(t,(t,()),True)
for t in V.levels[5]:
    shifted_difference(t,(t,))
C=Counter()
def paths(t):
    w='';seq=[]
    while ht:=[u for u in t if V.size(u)>=5]:
        assert len(ht)==1
        u=ht[0];w='X'*(V.size(t)-1-V.size(u))+w
        seq.append((u,w));w='L'+w;t=u
    return seq
def pay(t):
    hs=[u for u in t if V.size(u)>=5]
    if len(hs)>1:
        assert len(t)==2 and V.size(t)==11 and all(V.size(v)==5 for v in hs)
        C['square at root']+=1;return
    traces=paths(t);i=0
    while i<len(traces):
        u,w=traces[i];g=V.size(u);d=len(w)
        nxt=None
        if d<=2:k='honest'
        elif g==7 and d==3 and (hi:=[a for a in u if V.size(a)>=5]):
            assert len(hi)==1;t0=hi[0]
            if V.size(t0)==5:
                assert len(u)==2 and () in u
                assert traces[i+1]==(t0,'XL'+w)
                nxt=2;k='actual sibling-leaf pair'
            else:
                assert V.size(t0)==6 and len(u)==1 and traces[i+1]==(t0,'L'+w)
                if len(t0)==1:
                    assert V.size(t0[0])==5 and traces[i+2]==(t0[0],'LL'+w)
                    nxt=3;k='actual double-unary triple'
                else:nxt=2;k='prime grade-six unary pair'
        elif g==6 and len(u)==1:
            assert V.size(u[0])==5 and d in (3,4)
            assert traces[i+1]==(u[0],'L'+w)
            assert d==3 or w[0]=='X'
            nxt=2;k='grade-five unary pair' if d==3 else 'clocked grade-five unary pair'
        elif d==3:
            assert g in (5,6,7) and all(V.size(t0)<=4 for t0 in u)
            k='prime cubic'
        elif d==4:
            assert g in (5,6) and w[0]=='X' and all(V.size(t0)<=4 for t0 in u)
            k='prime clock-cubic'
        elif d==5:
            assert g==5 and w.startswith('XX')
            k='prime double-clock-cubic'
        else:raise AssertionError((u,w))
        C[k]+=1;i+=nxt or 1
T=[()]
tt=0
for n in range(1,12):
    tt+=len(T)
    for t in T:pay(t)
    T=sorted({u for t in T for u in V.graft(t)})
assert tt==3047
assert C['square at root']==45
print('Through-eleven count and complete actual source census',tt,dict(C))
