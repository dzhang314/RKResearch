"""True pure-quartic-old chronology, four lower grades and literal three folds."""
from after3_low import *
from pathlib import Path
import runpy
import os
from hashlib import sha256

def Q_E(y,Y,d,Q):
    s=Q(Y[0]);d=Q(d)
    a=s*s/2+d
    return 2*d/3+(a-s**3/3-2*d/3)*(y-1)/(s-1)
def Q_F(y,Y,d,Q):
    s=Q(Y[0]);d=Q(d)
    return -(s*s/2+d)*(y-1)/(2*(s-1))

def physical():
    a,T,g,mass=mesh()
    Y=[v/a for v in T]
    ys,gg,d,E,F,G,J,LL,pure=seed(False)
    q=[v/g[0]for v in g[:-1]]
    for i,v in enumerate(gg):eq(q[i]-Q(v))
    G,J=[list(map(Q,P))for P in (G,J)]
    D=[-o/2]+[Q(d)/v for v in q]
    C=[o]+Y[:-1]
    pre=[[v**j for v in C]for j in range(1,4)]+[D,[u*v for u,v in zip(C,D)]]
    L=[list(map(Q,p))for p in LL]
    for i in range(3,10):
        y=Y[i];r=q[i]
        U=[y*y/2+Q(d)/r,y**3/3+Q_E(y,ys,d,Q)/r,y**4/4+ev(G,y,z)/r,
           Q_F(y,ys,d,Q)/r,ev(J,y,z)/r]
        k=min(i+1,5)
        v=solve([p[:k]for p in pre[:k]],U[:k],Q,guard)
        for p,x in zip(pre[k:],U[k:]):eq(dot(p,v,z)-x)
        L.append(v)
    eq(-o/4+ev(G,o,z)/(2*Q(d))-Q(pure))
    guard(D[4]); guard(L[4][4])
    # Full actual nonconstant through-three frame remains injective on scalar
    # values themselves (not only nominal-zero combinations).
    ns=[Y[i] for i in (0,1,2,4)]
    de=[D[1+i] for i in (0,1,2,4)]
    guard(linterp(ns,de,Q,guard)[-1])
    b=[o,o,-o,-o]+mass
    yy=[z,o,z,o]+Y
    raw=[[],[o],[z,z],[o,z,z]]
    for i,p in enumerate(L):
        raw.append([Y[i]-sum(p,z),p[0],z,z]+p[1:]+[z]*(i+1-len(p)))
    raw.append([o/a]+[z]*13)
    plain=[v[:]for v in raw]
    assert all(len(v)==i for i,v in enumerate(raw))
    for i in range(8,15):
        t0=raw[i][7]*b[2]/b[7]
        raw[i][2]+=t0;raw[i][0]-=t0
        eq(raw[i][2]/b[2]-raw[i][7]/b[7])
        eq(raw[i][2]+raw[i][0]-plain[i][0])
    def words(n,P,Q0,p):
        if n:
            for v,u in zip(P,Q0):eq(v-u)
            eq(Q0[0]-Q0[2]);eq(Q0[1]-Q0[3])
            r=[q[i]*(Q0[4+i]-ev(p,y,z))for i,y in enumerate(Y[:-1])]
            if n<=1:
                for v in r:eq(v)
            else:
                B=linterp(Y[:n-1],r[:n-1],Q,guard)
                for u,v in zip(Y,r):eq(ev(B,u,z)-v)
        if n==4:return 1
        return 1+words(n+1,[a*b for a,b in zip(P,yy)],[a*b for a,b in zip(Q0,yy)],[z]+p)+words(
            n+1,[dot(r,P,z)for r in plain],[dot(r,Q0,z)for r in raw],[z]+[t/(i+1)for i,t in enumerate(p)])
    assert words(0,[o]*15,[o]*15,[o])==31
    print('First pure-old direction appears at quartic; all 31 original reverse words before/after gauge; live independent receiving zero')
    root=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
    he=root/'erk12-f8-separated-endpoint-ten'/'verify.py'
    assert sha256(he.read_bytes()).hexdigest()=='2237b6797207106bf874742c69b887a1a0a650358b8997b9a21e4721d9ce3b9d'
    F,D,*_=runpy.run_path(str(he))['forward']()
    F=[[Q(v)for v in p]for p in F];D=[[Q(v)for v in p]for p in D]
    A=[p[:]for p in F]; bb=[z]*8;c=[sum(p,z) for p in F]
    X=[o-a*y for y in yy];idx=lambda i:22-i
    folds={idx(14):0,idx(3):idx(13),idx(2):idx(7)}
    slot=dict(enumerate(range(8)))
    for i in range(14,-1,-1):
        j=idx(i); J=list(range(14,i,-1))
        v=[a*b[t]*raw[t][i]/b[i]for t in J]
        fr=[dot(p,[X[i]**(k+1)/(k+1)for k in range(5)],z)-dot(v,[ev(p,X[t],z)for t in J],z)for p in zip(*D)]+v
        assert len(fr)==j
        row=[z]*len(A)
        for k,v in enumerate(fr):row[slot[k]]+=v
        if j in folds:
            k=slot[j]=slot[folds[j]]
            for x,y in zip(row,A[k]+[z]*(len(row)-k)):eq(x-y)
            eq(X[i]-c[k]);bb[k]+=b[i]
        else:
            slot[j]=len(A);A.append(row);bb.append(b[i]);c.append(X[i])
    assert list(map(len,A))==list(range(20))
    for j,k in combinations(range(20),2):
        assert any(0 not in x-y for x,y in zip(A[j]+[z]*(20-j),A[k]+[z]*(20-k)))
    for p,x in zip(A,c):eq(sum(p,z)-x)
    j=slot[idx(7)];k=slot[idx(8)]
    guard(A[j][k]);guard(bb[j]);assert j>k>7
    print('True 23→20 with three full receiving-row merges; separate active primal one preserved')
    return A,bb
if __name__=='__main__':physical()
