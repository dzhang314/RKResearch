"""Independent exact literal block/ancestry replay; no construction or reduced gates are imported."""
from functools import cache
from fractions import Fraction
from itertools import product
from math import prod
import gzip,json,sys
from specialize8 import Field,Poly,FQ
def load(f):
    with gzip.open(f,'rt')as x:return json.load(x)
@cache
def graft(t):
    out={tuple(sorted(t+((),)))}
    for i,u in enumerate(t):
        for v in graft(u):out.add(tuple(sorted(t[:i]+(v,)+t[i+1:])))
    return out
@cache
def size(t):return 1+sum(map(size,t))
@cache
def fact(t):return size(t)*prod(map(fact,t))
def run(literal,trace):
    D=load(literal);W=load(trace)
    poly=lambda v:Poly([FQ(t)for t in v])
    F=Field(poly(D['vpoly']),poly(D['s2']));Q=F.make
    Z,O=Q(),Q(1)
    elem=lambda e:Q((poly(e[0]),poly(e[1])))
    mat=lambda M:[[elem(t)for t in row]for row in M]
    A,b,c=mat(D['A']),[elem(t)for t in D['b']],[elem(t)for t in D['c']]
    raw,braw=mat(W['rawA']),[elem(t)for t in W['rawb']]
    L,wr=mat(W['reverse']),[elem(t)for t in W['reverse_b']]
    DF=mat(W['forward_decoder'])
    assert len(A)==len(b)==len(c)==21 and len(raw)==len(braw)==29 and len(L)==len(wr)==20
    assert all(len(row)==i for M in (A,raw,L)for i,row in enumerate(M))
    assert all(wr) and c==[sum(r,Z)for r in A]
    assert not any(braw[:9]) and braw[9:]==wr[::-1]
    cy=[sum(r,Z)for r in L];cx=[1-x for x in cy]
    X=tuple(zip(*DF))
    powv=lambda x,n:[x**j for j in range(n)]
    dt=lambda x,y:sum((u*v for u,v in zip(x,y)),Z)
    for i in range(20):
        ri=19-i
        t=[wr[19-j]*L[19-j][ri]/wr[ri]for j in range(i)]
        assert t==raw[9+i][9:]
        cc=cx[ri];powers=[cc**(j+1)/(j+1)for j in range(5)]
        for j,u in enumerate(t):
            powers=[a-u*b for a,b in zip(powers,powv(cx[19-j],5))]
        assert raw[9+i][:9]==[dt(row,powers)for row in X]
        assert sum(raw[9+i],Z)==cc
    aliases=dict(D['aliases'])
    m=[]; nn=0; bb=[Z]*21
    for i,row in enumerate(raw):
        k=m[aliases[i]] if i in aliases else nn
        if i not in aliases:nn+=1
        col=[Z]*21
        for j,v in enumerate(row):col[m[j]]=col[m[j]]+v
        assert col==A[k]+[Z]*(21-len(A[k]))
        m.append(k);bb[k]=bb[k]+braw[i]
    assert nn==21 and bb==b
    print('independent literal width, strictness, chronological weighted transpose, primitive attachment and fold binding passed',flush=True)
    for i in range(6):
        assert wr[i]==-wr[i+6] and L[i+6]==L[i]+[Z]*6 and cx[i]==cx[i+6]
    assert all(dt(wr[12:],[x**n for x in cx[12:]])==O/(n+1)for n in range(12))
    af=raw[:9]
    @cache
    def forward(t):
        p=[inrow(u)for u in t]
        out=[]
        for ii in range(9):
            r=O
            for u in p:r=r*u[ii]
            out.append(r)
        return out
    @cache
    def inrow(t):return [dt(x,forward(t))for x in af]
    @cache
    def rho(t):
        n=size(t);s=n*(O/fact(t))
        t=[dt(row,forward(t))for row in DF]+[Z]*max(0,n-5)
        return [-x+(s if i==n-1 else 0)for i,x in enumerate(t)]
    # Independently compute all original reverse words; X is its primal-time diagonal.
    @cache
    def reverse_word(w):
        if not w:return [O]*20,[O]
        v,p=reverse_word(w[1:])
        return ([dt(r,v)for r in L],[Z]+[x/(j+1)for j,x in enumerate(p)]) if w[0]=='L' else (
           [c*x for c,x in zip(cx,v)], [x-(p[j-1]if j else Z) for j,x in enumerate(p+[Z])])
    def evalp(p,x):
        a=Z
        for t in reversed(p):a=t+x*a
        return a
    chars='LX'
    for n in range(4):
        for w in map(''.join,product(chars,repeat=n)):
            v,p=reverse_word(w);u,q=reverse_word('L'+w)
            assert all(v[i]==evalp(p,cy[i]) and u[i]==evalp(q,cy[i])for i in range(12,20))
    # Exact source scalar moments: polynomials f(X)=X^j against original word states.
    @cache
    def dual(w):
        a,_=reverse_word(w);d,_=reverse_word('L'+w)
        assert all(a[i]==a[i+6] and d[i]==d[i+6]for i in range(6))
        out=[]
        for j in range(7):
            out.append(dt(wr[12:],[cx[i]**j*(d[i]-cx[i]*a[i]/(j+1))for i in range(12,20)]))
        return out
    def source(t,w="",multiple=Fraction(1)):
        for i,u in enumerate(t):
            if size(u)<6:continue
            h=t[:i]+t[i+1:]
            word='X'*sum(map(size,h))+w
            k=multiple/prod(map(fact,h))
            if len(word)>3:yield (u,word,k)
            yield from source(u,'L'+word,k)
    @cache
    def contrib(u,w):return dt(rho(u),dual(w))
    total=0;counts=[];active=0;paired=0
    U=[()]
    for n in range(1,13):
        counts.append(len(U));total+=len(U)
        for t in U:
            if n<=5:assert not any(rho(t))
            difference=Z; nr=0
            for u,w,m in source(t):
                assert 6<=size(u)<=7 and 4<=len(w)<=5
                v=contrib(u,w)
                if v:
                    nr+=1
                    difference=difference+v*FQ(m.numerator,m.denominator)
            assert not difference,(n,t)
            if nr:active+=nr;paired+=1
        print('graft source order',n,len(U),'cumulative',total,flush=True)
        if n<12:U=set().union(*(graft(t)for t in U))
    assert counts==[1,1,2,4,9,20,48,115,286,719,1842,4766] and total==7813
    nextb=13*dt(b,[t**12 for t in c])-1
    assert nextb==elem(D['bush']) and nextb
    print('7,813 exact rooted identities, with',active,'nonzero primitive contributions paired in',paired,'trees; next bush nonzero',flush=True)
if __name__=='__main__':run(*sys.argv[1:])
