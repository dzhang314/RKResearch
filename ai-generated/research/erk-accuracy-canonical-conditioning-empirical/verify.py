"""Independent explicit path enumeration and roundoff counterexample."""
from conditioning import *
from itertools import combinations
def explicit(T):
    A,b=T;s=len(b);W=[Q(0)]*s;D=defaultdict(Q);R=[Q(1)]+[Q(0)]*s
    for ell in range(1,s+1):
        for p in combinations(range(s),ell):
            w=b[p[-1]]*math.prod(A[i][j]for j,i in zip(p,p[1:]))
            if not w:continue
            R[ell]+=w;W[ell-1]+=abs(w)
            E=(('b',p[-1]),)+tuple(('a',i,j)for j,i in zip(p,p[1:]))
            for e in E:D[ell,e]+=w
    C=[sum(abs(v)for (k,e),v in D.items()if k==ell)for ell in range(1,s+1)]
    def trim(r):
        while len(r)>1 and not r[-1]:r.pop()
        return r
    return list(map(trim,(W,C,R)))
# Signed rational test; append a cancelled intra-class link and a dead stage.
A=((),(Q(1,2),),(Q(-1),Q(2)));b=(Q(1,3),Q(-1,4),Q(11,12))
assert list(profile((A,b)))==explicit((A,b))
T=(A,b)
for m in (2,3):
    z=[i for i in range(len(b))for j in range(m)]
    B=tuple(tuple((A[z[i]][z[j]]/m if z[j]<z[i]else Q(0))for j in range(i))for i in range(len(z)))
    c=tuple(b[i]/m for i in z)
    assert profile((B,c))==profile(T)
    D=Domain({'kind':'rational','ring':None});Q0,r=quotient(D,(B,c));assert Q0==T and r['canonicalCertified']
    assert list(profile((B,c)))==explicit((B,c))
    # Signed cancellation into the same equivalent class.
    B=list(map(list,B));c=list(c);B[1][0]=Q(0)
    B[m][0]+=Q(4);B[m][1]-=Q(4);c[0]+=Q(7);c[1]-=Q(7)
    # Append dead stage with incoming edges only.
    B.append([Q(1)]*len(c));c.append(Q(0));U=tuple(map(tuple,B)),tuple(c)
    Q0,r=quotient(D,U);assert Q0==T and r['canonicalCertified'] and r['prunedStages']==1
    assert list(profile(U))==explicit(U)
    for p0,p1 in zip(profile(T)[:2],profile(U)[:2]):
        assert all(x<=y for x,y in zip(p0,p1))
# Exact binary separate-operation arithmetic, no coefficient quantization.
counter=[]
for q in (4,11,24,53,113):
    M=Q(2)**(q-1);T=((),(Q(0),)),(M+1,-M)
    D=Domain({'kind':'rational','ring':None});V,red=quotient(D,T)
    assert V==( ((),), (Q(1),) )and red['canonicalCertified']
    W0,D0,_=profile(T);assert W0==D0==[2*M+1]
    W1,D1,_=profile(V);assert W1==D1==[Q(1)]
    with g.context(precision=q):
        a,b=g.mpfr(M+1),g.mpfr(-M);f=g.mpfr(Q(3,2));assert Q(a)==M+1 and Q(b)==-M and Q(f)==Q(3,2)
        x=a*f;y=b*f;d=x+y
        assert Q(x)==Q(3,2)*M+2 and Q(y)==-Q(3,2)*M and Q(d)==2
        assert Q(g.mpfr(1)*f)==Q(3,2)
        assert Q(a*g.mpfr(1)+b*g.mpfr(1))==1
    counter.append(dict(bits=q,rawW=str(2*M+1),rawD1=str(2*M+1),canonicalW='1',canonicalD1='1',arithmeticError='1/2',constantOneError='0'))
import json
from pathlib import Path
Path('counterexample.json').write_text(json.dumps(counter,indent=1,sort_keys=True)+'\n')
print('Exact path checks, quotient/duplication, and all five precision counterexamples passed.')
