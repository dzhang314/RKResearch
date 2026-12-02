"""Genuine two-ear cubic zero, original low words, and actual forward/reverse folds."""
from mesh import *
from pathlib import Path
import runpy
import os
from hashlib import sha256
def physical():
    a,T,g,mass=mesh()
    Y=[v/a for v in T]
    s,t,_,w,x=Y[:5]
    f=[z]*10;e=[z]*10
    f[0]=-s*s/4; f[1]=z
    e[0]=s*s*(3-2*s)/6; e[1]=t*t*(3*s-2*t)/6
    guard(e[1]);guard(f[0])
    q=[v/g[0]for v in g[:-1]];R=[o/v for v in q]
    for a0 in (e,f):
        P=linterp(Y[:2],[v*u for v,u in zip(a0,q)],Q,guard)
        for i in range(2,10):a0[i]=ev(P,Y[i],z)*R[i]
    Dold=-o/2
    L=[[s*s/2],[z,t*t/(2*s)]]
    C=[o]+Y[:-1]
    DR=[Dold]+[z]*10
    vals=[z]+R
    fr=[[v for v in C],[v*v for v in C],DR,vals,[v**3 for v in C],[v*w for v,w in zip(C,vals)]]
    L.append(solve([row[:3]for row in fr[:3]],[z,e[2],f[2]],Q,guard))
    assert any(0 not in v for v in L[-1][1:])
    F=[linterp(Y[:3],[q[i]*(dot(row,v,z)-(Y[i]**4/4 if j==4 else z))
                        for i,v in enumerate(L)],Q,guard)for j,row in enumerate(fr)if j in (3,4,5)]
    for i in range(3,10):
        y=Y[i];v=[ev(p,y,z)*R[i]for p in F]
        U=[y*y/2,y**3/3+e[i],f[i],v[0],y**4/4+v[1],v[2]]
        k=min(i+1,6)
        rr=solve([row[:k]for row in fr[:k]],U[:k],Q,guard)
        for row,x in zip(fr[k:],U[k:]):eq(dot(row,rr,z)-x)
        L.append(rr)
    guard(L[3][3])
    raw=[[z]*0,[o],[z,z],[o,z,z]]
    for i,p in enumerate(L):
        raw.append([Y[i]-sum(p,z),p[0],z,z]+p[1:]+[z]*(i+1-len(p)))
    raw.append([o/a]+[z]*13)
    plain=[v[:]for v in raw]
    assert all(len(v)==i for i,v in enumerate(raw))
    b=[o,o,-o,-o]+mass
    yy=[z,o,z,o]+Y
    for i in range(7,15):
        t0=raw[i][6]*b[2]/b[6]
        raw[i][2]+=t0;raw[i][0]-=t0
        eq(raw[i][2]/b[2]-raw[i][6]/b[6])
        eq(raw[i][2]+raw[i][0]-plain[i][0])
    def words(n,P,Q0,p):
        if n:
            for v,u in zip(P,Q0):eq(v-u)
            eq(Q0[0]-Q0[2]);eq(Q0[1]-Q0[3])
            r=[q[i]*(Q0[4+i]-ev(p,y,z))for i,y in enumerate(Y[:-1])]
            if n<=2:
                for v in r:eq(v)
            else:
                B=linterp(Y[:n-1],r[:n-1],Q,guard)
                for u,v in zip(Y,r):eq(ev(B,u,z)-v)
        if n==4:return 1
        return 1+words(n+1,[a*b for a,b in zip(P,yy)],[a*b for a,b in zip(Q0,yy)],[z]+p)+words(
            n+1,[dot(r,P,z)for r in plain],[dot(r,Q0,z)for r in raw],[z]+[t/(i+1)for i,t in enumerate(p)])
    assert words(0,[o]*15,[o]*15,[o])==31
    print('Genuine cubic rank two; all 31 original reverse words before and after gauge; actual zero cubic receiving/transmitting')
    root=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
    he=root/'erk12-f8-separated-endpoint-ten'/'verify.py'
    assert sha256(he.read_bytes()).hexdigest()=='2237b6797207106bf874742c69b887a1a0a650358b8997b9a21e4721d9ce3b9d'
    F,D,*_=runpy.run_path(str(he))['forward']()
    F=[[Q(v)for v in p]for p in F];D=[[Q(v)for v in p]for p in D]
    A=[p[:]for p in F]; bb=[z]*8;c=[sum(p,z) for p in F]
    X=[o-a*y for y in yy];idx=lambda i:22-i
    folds={idx(14):0,idx(3):idx(13),idx(2):idx(6)}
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
    j=slot[idx(6)];k=slot[idx(7)]
    guard(A[j][k]);guard(bb[j]);assert j>k>7
    print('True 23→20 with three full receiving-row merges; separate active primal one preserved')
    return A,bb
if __name__=='__main__':physical()
