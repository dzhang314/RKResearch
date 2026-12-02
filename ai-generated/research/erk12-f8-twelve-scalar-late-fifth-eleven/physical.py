"""Lift the exact local root to actual quadrature, reverse words and 20 stages."""
from bound import *
from hashlib import sha256
from itertools import product
import os
from functools import lru_cache
from fractions import Fraction

F8_SHA='cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8'


def integral(p):
    return sum((v/(j+1) for j,v in enumerate(p)),zero)


def d0(a,b):
    return dot(a,b,zero)


def scalar(K):
    a,T=K['a'],K['T']
    mesh=[zero,one,*T]
    Q=K['P']
    bare=[integral(nodal(mesh[:i]+mesh[i+1:],aQ)) for i in range(12)]
    mass=[g/prod(v-x for j,x in enumerate(mesh) if i!=j)
          for i,(g,v) in enumerate(zip(bare,mesh))]
    for j in range(12):
        audit(d0(mass,[x**j for x in mesh])-one/(j+1))
    co=[g/bare[2] for g in bare[2:]]
    for v,c in zip(co,K['C']+[K['cy']]):
        audit(v-c)
    assert all(aQ('.001')<abs(m)<aQ('7') for m in mass)
    assert all(0<v<1 for v in T)
    guard(ev(Q[6],one,zero)+one/5)
    assert len(Q[6])==len(Q[7])==5
    print('all 12 actual scalar weights live, .001<|mass|<7; all nonendpoints interior')
    return mesh,mass,co


def reverse(K, mass, co):
    a,T,P=K['a'],K['T'],K['P']
    Y=[*K['Y'],*(v/a for v in T[7:])]
    taps=K['G']+[K['gy']]
    VA=V(Y[:8],co[:8],aQ,True)
    for y,d in zip(Y[8:],co[8:]):
        taps.append(solve(VA,target(P,y,d,aQ)))
    taps.append(solve(VA,target(P,one,one,aQ))+[zero]*2)
    Y += [one]
    co = [*co,one]
    for i,(g,y,d) in enumerate(zip(taps,Y,co)):
        if i:
            original(g,V(Y[:len(g)],co[:len(g)],aQ,True),P,y,d,aQ,audit)
    G=[[],[one],[],[one],[]]
    for i,row in enumerate(taps[1:],start=1):
        G.append([Y[i]-sum(row,zero),row[0],zero,zero,zero,*row[1:]])
    G+=[[one/a]+[zero]*14]
    PhY=[zero,one,zero,one,zero,*Y[1:],one/a]
    L=[one,one,-one,-one,mass[0],*mass[3:],mass[2],mass[1]]
    assert len(G)==len(L)==len(PhY)==16
    for i,row in enumerate(G):
        assert len(row)<=i
        audit(sum(row,zero)-PhY[i])
        assert all(j>=len(row) or row[j].is_zero() for j in (2,3,4,14,15))

    # Read all true raw word vectors and evaluate their mathematical polynomial
    # representations independently of the chronological coordinate solve.
    W={'':([one]*16,one,[zero])}
    at=[14,*range(5,14),14]
    for n in range(1,6):
        for v in product('LY',repeat=n):
            v=''.join(v)
            p,c,S=W[v[1:]]
            if v[0]=='Y':
                p=[x*y for x,y in zip(p,PhY)]
                S=[zero,*S]
            else:
                q=[zero]
                for i,b in enumerate(S):
                    if b.is_zero():
                        continue
                    assert i<4
                    q=add(q,scale(P[i+3 if i<3 else 7],b),zero)
                if n>1:
                    q=add(q,scale(P[n-2 if n<5 else 6],c),zero)
                p=[d0(row,p) for row in G]
                c=c/n
                S=q
            if n==3 and len(S)>3:
                # The only length-two cofactor is a multiple of D. Hence
                # D[0] P[3] + D[1] P[4] = D F kills degree three exactly.
                for a in S[3:]:
                    audit(a)
                S=S[:3]
            assert all(x.is_zero() for x in S[n:])
            W[v]=(p,c,S)
            for i,x,d in zip(at,Y,co):
                audit(p[i]-c*x**n-ev(S,x,zero)/d)
            for j in [0,2,4]:audit(p[j])
            audit(p[1]-p[3])
            if n<=4:audit(p[1]-p[14])
    diff=W['LYYYY'][0][1]-W['LYYYY'][0][14]
    guard(diff)
    audit(diff+one/5+ev(P[6],one,zero))
    assert len(W)==63
    print('all 62 original nonconstant reverse words; shared through four, only degree-four fifth cofactors')
    print('true old-minus-L at grade five',diff.str(24))
    return G,PhY,L


def check_forward(F,D):
    assert list(map(len,F))==list(range(8)) and len(D)==5
    assert all(len(r)==8 for r in D)
    @lru_cache(None)
    def size(t):
        return 1+sum(map(size,t))
    @lru_cache(None)
    def density(t):
        return size(t)*prod(map(density,t))
    @lru_cache(None)
    def weight(t):
        if not t:
            return [Fraction(1)]*8
        out=[[sum(x*y for x,y in zip(row,weight(u))) for row in F] for u in t]
        return [prod(a) for a in zip(*out)]
    pool=[]
    for n in range(1,6):
        def trees(start,rem,s):
            if rem==0:
                yield s
                return
            for i in range(start,len(pool)):
                a=pool[i]
                k=size(a)
                if k>rem:break
                yield from trees(i,rem-k,s+(a,))
        level=list(trees(0,n-1,()))
        for t in level:
            assert [sum(x*y for x,y in zip(r,weight(t))) for r in D]==[
                Fraction(n,density(t)) if j==n-1 else Fraction(0) for j in range(5)]
        pool+=level
    assert len(pool)==17


def splice(a,R,Y,L):
    # Exhaustively fuse the four pairs only after transposition and decoder
    # attachment, summing both incoming columns and output weights.
    source=Path(os.environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
    src=source/'erk11-fourteen-joint-positive-shifts'/'opening.json'
    assert sha256(src.read_bytes()).hexdigest()==F8_SHA
    d=json.loads(src.read_text())
    th=Fraction(8,3)
    def q(z):
        p,r=z
        def p0(a):return sum(Fraction(v)*th**i for i,v in enumerate(a))
        return p0(p)/p0(r)
    assert all(q(v) for v in d['pivots'])
    F=[[q(v)/th for v in row] for row in d['A']]
    D=[[q(v)*th**j for v in row] for j,row in enumerate(d['Pi'])]
    assert D[0]==[1]+[0]*7
    assert list(map(sum,zip(*D)))==[0]*7+[1]
    assert [sum(v/Fraction(j+1)for j,v in enumerate(col))for col in zip(*D)]==F[-1]+[0]
    check_forward(F,D)
    print('independent exact rational F8 decoder: all 17 original size-one-through-five children and literal endpoint rows')
    C=[one-a*y for y in Y]
    n=16
    b=[zero]*8
    raw=[list(map(aQ,r)) for r in F]
    for i in range(n-1,-1,-1):
        js=list(range(n-1,i,-1))
        v=[a*L[j]*(R[j][i] if i<len(R[j]) else zero)/L[i] for j in js]
        left=[ev([zero]+[aQ(c/Fraction(k+1)) for k,c in enumerate(col)],C[i],zero)-
                  d0(v,[ev(list(map(aQ,col)),C[j],zero) for j in js]) for col in zip(*D)]
        raw.append(left+v)
        b.append(L[i])
    loc=lambda i:8+n-1-i
    fold={loc(15):0,loc(4):7,loc(2):loc(4),loc(3):loc(14)}
    C=[aQ(sum(row)) for row in F]+C[::-1]
    out=[];bw=[];clock=[];where={}
    for i,row in enumerate(raw):
        assert len(row)==i
        v=[zero]*len(out)
        for j,a in enumerate(row):
            v[where[j]]+=a
        if i in fold:
            j=where[i]=where[fold[i]]
            for x,y in zip(v,out[j]+[zero]*(len(v)-j)):
                audit(x-y)
            audit(C[i]-clock[j])
            bw[j]+=b[i]
        else:
            where[i]=len(out)
            out.append(v)
            clock.append(C[i])
            bw.append(b[i])
    assert list(map(len,out))==list(range(20))
    for r,y in zip(out,clock):
        audit(sum(r,zero)-y)
    assert all(any(0 not in x-y for x,y in zip(v+[zero]*(20-len(v)),
                     w+[zero]*(20-len(w)))) for v,w in combinations(out,2))
    audit(sum(bw,zero)-one)
    print('four genuine physical full-row folds, 20 distinct literal strict rows')
    return out,bw


def tableau(with_data=False):
    K=contract()
    mesh,b,co=scalar(K)
    H=splice(K['a'],*reverse(K,b,co))
    return (*H,K) if with_data else H

if __name__=='__main__':
    tableau()
