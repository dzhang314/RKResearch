"""Original signed active-origin folds and all 63 literal reverse-word checks."""
import os
import runpy
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from after3_bound import *
from after3_util import ev,integ,solve

def control_source():
    root=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
    return root/'erk12-f8-separated-endpoint-ten'/'verify.py'

def physical(K,verbose=True):
    p=control_source()
    assert sha256(p.read_bytes()).hexdigest()=='2237b6797207106bf874742c69b887a1a0a650358b8997b9a21e4721d9ce3b9d'
    h=runpy.run_path(str(p))
    F,D,*_=h['forward']()
    F=[[Q(x)for x in row]for row in F];D=[[Q(x)for x in row]for row in D]
    L=K['L'];Y=K['Y'];rawb=K['b'];a=K['a'];N0=len(Y)
    # Verify original increasing reverse word recursion before the signed transpose.
    C=Y
    rankrows=[[y**j for y in C[4:-1]]for j in range(4)]+[K['chi']]
    def hit(f,level):
        co=[K['gamma'][i]*a for i,a in enumerate(f)]
        if level<2:
            for v in co:eq(v)
        elif level<5:
            m=level-1
            A=[[row[i]for row in rankrows[:m]]for i in range(m)]
            t=solve(A,co[:m],Q,guard)
            for i,u in enumerate(co):eq(u-dot(t,[r[i]for r in rankrows[:m]],z))
        else:
            A=[[row[i]for row in rankrows]for i in range(5)]
            t=solve(A,co[:5],Q,guard)
            for i,u in enumerate(co):eq(u-dot(t,[r[i]for r in rankrows],z))
    def recurse(n,W0,W1,p):
        if n:
            assert len(W0)==len(W1)==N0
            for x,y in zip(W0,W1):eq(x-y)
            eq(W0[0]-W0[2]);eq(W0[1]-W0[3])
            hit([W1[i]-ev(p,C[i],z)for i in range(4,N0-1)],n)
        if n==5:return 1
        b=lambda A,W:[dot(r,W,z)for r in A]
        return 1+recurse(n+1,[x*y for x,y in zip(W0,C)],
              [x*y for x,y in zip(W1,C)],[z]+p)+recurse(n+1,b(K['plain'],W0),b(L,W1),[z]+[x/(j+1)for j,x in enumerate(p)])
    assert recurse(0,[u]*N0,[u]*N0,[u])==63
    assert all(len(r)==i for i,r in enumerate(L))
    d0=K['d']/K['gamma'][3]
    guard(d0);guard(L[8][7]*d0)
    ix=lambda i:8+N0-1-i
    X=[u-a*y for y in Y]
    # Physically merge scalar T=1 with forward 0 and both literal signed old negative rows.
    folds={ix(14):0,ix(3):ix(13),ix(2):ix(7)}
    A=[list(r)for r in F];bb=[z]*8;c=[sum(r,z)for r in F];slot=dict(enumerate(range(8)))
    for i in range(N0-1,-1,-1):
        p=ix(i);js=list(range(N0-1,i,-1));v=[a*rawb[j]*L[j][i]/rawb[i]for j in js]
        full=[dot(col,[X[i]**(k+1)/(k+1)for k in range(5)],z)
                -dot(v,[ev(col,X[j],z) for j in js],z)for col in zip(*D)]+v
        assert len(full)==p
        vals=[z]*len(A)
        for j,w in enumerate(full):vals[slot[j]]+=w
        if p in folds:
            k=slot[p]=slot[folds[p]]
            eq(X[i]-c[k])
            for l,r in zip(vals,A[k]+[z]*(len(vals)-k)):eq(l-r)
            bb[k]+=rawb[i]
        else:
            slot[p]=len(A);A.append(vals);bb.append(rawb[i]);c.append(X[i])
    assert list(map(len,A))==list(range(20))
    for row,x in zip(A,c):eq(sum(row,z)-x)
    same=slot[ix(7)]; pivot=slot[ix(8)]
    eq(c[same]-c[7]);eq(c[same]-u)
    assert same>7 and 7<pivot<same
    guard(A[same][pivot]);guard(bb[same])
    assert any(0 not in v[-1] for v in K['qcoeffs'])
    for i,j in combinations(range(20),2):
        assert any(0 not in l-r for l,r in zip(A[i]+[z]*(20-i),A[j]+[z]*(20-j)))
    if verbose:
        print('All 63 original words before/after signed gauge; genuine late T=0 defect, emitted tap and live fifth contrast')
        print('23 true raw rows, three actual receiving-row identities, distinct strict 20; folded active endpoint remains separate')
    return A,bb
if __name__=='__main__':physical(contract())
