"""Exact planar-family enumeration and direct full-support sign test."""
from itertools import product
from tree_norm import tree_data,defects
from fractions import Fraction as F
import json,sys

def chain(r):
    t=()
    for _ in range(r-1):t=(t,)
    return t

def canon(t):
    return tuple(sorted(map(canon,t),key=lambda u:(size(u),u)))
def size(t):return 1+sum(map(size,t))

def make_problem(n):
    T,*_=tree_data(n)
    nodes=[t for r in range(1,n+1)for t in T[r]]
    idx={t:i for i,t in enumerate(nodes)}
    kids=[tuple(idx[u]for u in t)for t in nodes]
    tail=lambda t,r:idx[extend(t,n-r)]-len(nodes)+len(T[n])
    tall=idx[chain(n)]-len(nodes)+len(T[n])
    a=tail(((),()),3);d=tail((chain(2),chain(2)),5)
    probes=[(tail(((),)*k,k+1),tail(((),)*(k-1)+(chain(2),),k+2)if k<n-1 else None)
            for k in range(2,n)]
    return T[n],kids,tall,a,d,probes

def extend(t,k):
    for _ in range(k):t=(t,)
    return t

def c(mode,r):
    return (r-1)%4 if mode==0 else (r-1)%2

def evaluate(problem,mode,q):
    trees,kids,tall,*_=problem
    E=[0]
    for ch in kids[1:]:
        k=len(ch)
        z=sum(E[j]for j in ch)%4
        if k==1:y=(1+z)if mode==0 else (1-z)
        else:y=q[k-2][z%2]+z-z%2
        E.append(y%4)
    V=E[-len(trees):]
    assert all((v-V[tall])%2==0 for v in V)
    return tuple((v-V[tall])%4//2 for v in V)

def direct(problem,signs):
    """Return whether a full ±1 profile attains conventional L1."""
    trees,kids,tall,a,d,probes=problem
    assert len(signs)==len(trees) and all(x in (-1,1)for x in signs)
    bits=tuple(int(x!=signs[tall])for x in signs)
    # eta=-ad, so reflection iff the two relative signs differ.
    mode=bits[a]^bits[d]
    q=[]
    for k,(i,j)in enumerate(probes,2):
        q.append((c(mode,k+1)+2*bits[i],c(mode,k+2)+2*bits[j]if j is not None else c(mode,k+2)))
    return evaluate(problem,mode,q)==bits

def families(problem,n):
    for mode in range(2):
        for bits in product((0,1),repeat=2*n-5):
            q=[(c(mode,k+1)+2*bits[2*(k-2)],
                c(mode,k+2)+(2*bits[2*(k-2)+1]if k<n-1 else 0))for k in range(2,n)]
            yield mode,evaluate(problem,mode,q)

if __name__=='__main__':
    for n in range(5,10):
        P=make_problem(n);seen=[set(),set()]
        for m,b in families(P,n):
            assert b not in seen[m]
            seen[m].add(b)
            assert direct(P,[(-1)**x for x in b])
        assert not seen[0]&seen[1]
        count=2*sum(map(len,seen))
        assert count==2**(2*n-3)
        if n==5:
            f=();a=(f,);b=(a,);h=(f,f);j=(b,);c0=(f,f,f)
            old=[(j,),((h,),),((f,a),),(c0,),(f,b),(f,h),(a,a),(f,f,a),(f,f,f,f)]
            indices=[P[0].index(canon(t))for t in old]
            for signs in product((-1,1),repeat=9):
                s=[signs[i]for i in indices]
                assert direct(P,signs)==(s[4]==s[1] and s[5]==s[0])
        print(n,len(P[0]),len(seen[0]),len(seen[1]),count,flush=True)
    if len(sys.argv)>1:
        S=json.load(open(sys.argv[1]));n=6;P=make_problem(n)
        patterns=[b for _,b in families(P,n)]
        T,fact,sym,_=tree_data(n)
        for k in ('BuRK65','HH5','HH5S','BS5','CK5','DP5','Fehlberg45',
                  'rkdp65.other','rkv65.other','dverk65.other'):
            t=S[k];A=[[F(v)for v in row[:i]]for i,row in enumerate(t['A'])]
            b=list(map(F,t['b']))
            for r in range(1,n):
                assert not any(defects(A,b,{j:T[j]for j in range(1,r+1)},fact,F).values())
            d=defects(A,b,T,fact,F)
            e={t:v/sym[t]for t,v in d.items()}
            s=[(d[t]>0)-(d[t]<0)for t in P[0]]
            # Match only nonzero entries, including either global sign.
            W=any(all(not x or x==g*(-1)**b for x,b in zip(s,w))for w in patterns for g in (-1,1))
            if all(s):assert W==direct(P,s)
            strict=all(s) and not W
            if k=='BuRK65':
                x=chain(3);y=((),())
                trees=[extend(x,3),extend(y,3),extend(canon((x,())),1),extend(canon((y,())),1)]
                vals=[e[canon(t)]for t in trees]
                assert vals==list(map(F,('-7/11520','-1/2880','1/2304','-1/11520')))
                assert sum(x!=0 for x in s)==14 and sum(map(abs,e.values()))==F(5,1152)
                assert vals[0]*vals[1]*vals[2]*vals[3]<0 and min(map(abs,vals))==F(1,11520)
                strict=True
            # All-arity necessary sparse rule, valid independently of the planar families.
            for arity in range(2,n-2):
                trees=[chain(n),extend(((),)*arity,n-arity-1),
                       extend(((),)*(arity-1)+(chain(2),),n-arity-2),
                       extend(((),)*(arity-2)+(chain(2),chain(2)),n-arity-3),
                       extend(((),)*(arity-1)+(chain(3),),n-arity-3)]
                vals=[e[canon(t)]for t in trees]
                if all(vals) and vals[1]*vals[4]<0:strict=True
                if k=='dverk65.other' and arity==3:
                    assert vals==list(map(F,('1/2160','-1/32400','1/64800','-1/129600','1/12960')))
                    assert sum(x!=0 for x in s)==15 and sum(map(abs,e.values()))==F(739,486000)
                    delta=F(1,256);eta=F(1,4)
                    assert 2-8*delta-6*eta==F(15,32)>F(321,1024)==8*delta+4*(4*delta+eta)**2
                    assert min(map(abs,vals))*delta==F(1,33177600)
                    assert strict
            assert W!=strict
            print(k,sum(x!=0 for x in s),"saturates" if W else "strict",flush=True)
