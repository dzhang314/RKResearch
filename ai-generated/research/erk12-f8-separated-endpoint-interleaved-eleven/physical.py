"""Independent fifth-word checks and actual strict signed physical folds."""
from bound import *
from forward import exact_forward
import os
import runpy
from pathlib import Path
from hashlib import sha256
from kernel import ev,solve
from itertools import combinations
o=u
def physical(verbose=True):
    K=contract(verbose)
    a,T,b,raw,YY=[K[k]for k in ('a','T','b','L','Y')]
    X,Y=T,YY[6:-1]
    gamma=K['gamma']; chi=K['chi']
    base=[[t**k for t in Y]for k in range(3)]+[chi]
    def word(n,L0,L1,p):
        if n:
            for x,y in zip(L0,L1):eq(x-y)
            for j in range(3):eq(L1[j]-L1[j+3])
            co=[gamma[i]*(L1[6+i]-ev(p,Y[i],z))for i in range(9)]
            if n<=2:
                for v in co:eq(v)
            else:
                m=n-2 if n<5 else 4
                b=solve([[r[i]for r in base[:m]]for i in range(m)],co[:m],Q,guard)
                for i,v in enumerate(co):eq(v-dot(b,[r[i]for r in base[:m]],z))
        if n==5:return 1
        return 1+word(n+1,[x*y for x,y in zip(L0,YY)],[x*y for x,y in zip(L1,YY)],[z]+p)+word(
             n+1,[dot(v,L0,z)for v in K['plain']],[dot(v,L1,z)for v in raw],[z]+[x/(j+1)for j,x in enumerate(p)])
    assert word(0,[o]*16,[o]*16,[o])==63
    assert any(abs(row[-1])>Q('.1')for row in K['cc'])
    if verbose:print('All 63 original gauged and ungauged reverse words, live true fifth contrast')
    r=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
    c0=r/'erk12-f8-separated-endpoint-ten'/'verify.py'
    F,D,V,U,om,nu=exact_forward()
    assert sha256(c0.read_bytes()).hexdigest()=='2237b6797207106bf874742c69b887a1a0a650358b8997b9a21e4721d9ce3b9d'
    h=runpy.run_path(str(c0))
    if verbose:h['sources'](F,D,V,U,om,nu)
    F=[[Q(x)for x in row]for row in F]; D=[[Q(x)for x in row]for row in D]
    X=[o-a*y for y in YY]; ix=lambda i:8+15-i
    A=[list(v)for v in F]; bb=[z]*8; c=[sum(v,z)for v in F];where=dict(enumerate(range(8)))
    folds={ix(15):0,ix(3):ix(7),ix(4):ix(13),ix(5):ix(14)}
    for i in range(15,-1,-1):
        j=ix(i); J=list(range(15,i,-1))
        v=[a*b[s]*raw[s][i]/b[i]for s in J]
        row=[dot(p,[X[i]**(k+1)/(k+1)for k in range(5)],z)-dot(v,[ev(p,X[s],z)for s in J],z)for p in zip(*D)]+v
        assert len(row)==j
        U=[z]*len(A)
        for k,v in enumerate(row):U[where[k]]+=v
        if j in folds:
            k=where[j]=where[folds[j]]
            eq(X[i]-c[k])
            for x,y in zip(U,A[k]+[z]*(len(U)-k)):eq(x-y)
            bb[k]+=b[i]
        else:
            where[j]=len(A); A.append(U); bb.append(b[i]);c.append(X[i])
    assert list(map(len,A))==list(range(20))
    for p,x in zip(A,c):eq(sum(p,z)-x)
    for j,k in combinations(range(20),2):
        assert any(0 not in x-y for x,y in zip(A[j]+[z]*(20-j),A[k]+[z]*(20-k)))
    o0=where[ix(7)]; s0=where[ix(6)]; t0=where[ix(8)]
    assert s0>o0>t0>7
    guard(A[o0][t0]);guard(A[s0][o0]);guard(bb[o0])
    if verbose:print('All four literal 24→20 folds; strict 20 distinct real rows and live interleaved physical relay')
    return A,bb
if __name__=='__main__':physical()
