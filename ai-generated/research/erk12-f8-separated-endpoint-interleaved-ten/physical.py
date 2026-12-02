"""Physical interleaved receiving origin and independently checked literal folds."""
import os
import runpy
from pathlib import Path
from hashlib import sha256
from mesh_proof import *
def physical(verbose=True):
    a,u,T,g,mass=root(verbose)
    Y=[x/a for x in T]
    s,_,t=Y[:3]
    guard(3*u-2)
    kap=-3*u/(2*(3*u-2))
    # Actual d and e on the two nonorigin old histories.
    d=-u*u/2; es=-s*s*(2*s-3)*(3*u-2)/6
    guard(es)
    E=[es*g[0]/x for x in g[:-1]]
    e0=E[1];guard(e0)
    olde=[-u**3/3,u/2-o/3]
    # All plain rows first use only the positive old histories.
    old1=(es+s**3/3-s*s/2)/(u*(u-1));old2=s*s/2-u*old1
    L=[[s-old1-old2,old1,old2]]
    eq(d*old1-kap*es)
    M=[[u,o,s],[u*u,o,s*s],[d,z,z]]
    zz=solve(M,[z,e0,kap*e0],Q,guard)
    guard(zz[2])
    L.append([-sum(zz,z)]+zz)
    pure=[[u,o,s],[u*u,o,s*s],[u**3,o,s**3]]
    Rg=[dot(L[0][1:],pure[-1],z)-s**4/4,dot(zz,pure[-1],z)]
    Re=[dot(L[0][1:],olde,z),dot(zz,olde+[es],z)]
    G=linterp([s,z],[q/e for q,e in zip(Rg,E)],Q,guard)
    H=linterp([s,z],[q/e for q,e in zip(Re,E)],Q,guard)
    tt=solve(M,[t*t/2,t**3/3+E[2],kap*E[2]],Q,guard)
    extra=(E[2]*ev(H,t,z)-dot(tt,olde+[es],z))/e0
    guard(extra)
    eq(dot(tt,pure[-1],z)-t**4/4-E[2]*ev(G,t,z))
    L.append([t-sum(tt,z)-extra]+tt+[extra])
    C=[u,o,s,z,t]
    N=[[x**k for x in C]for k in (1,2,3)]+[[d,z,z,z,z],olde+E[:3]]
    for i,y in enumerate(Y[3:9],3):
        v=solve(N,[y*y/2,y**3/3+E[i],y**4/4+ev(G,y,z)*E[i],kap*E[i],ev(H,y,z)*E[i]],Q,guard)
        L.append([y-sum(v,z)]+v+[z]*(i-3))
    L.append([o/a]+[z]*11)
    p=o/(2*u)
    raw=[[],[u],[o-p,p],[z]*3,[u,z,z,z],[o-p,p,z,z,z]]
    plain=raw+[v[:3]+[z]*3+v[3:] for v in L]
    assert all(j==len(v)for j,v in enumerate(plain))
    assert len(plain)==16
    raw=[v[:]for v in plain]
    b=[o,o,o,-o,-o,-o]+mass
    YY=[z,u,o,z,u,o]+Y
    pairs=[(0,3,7),(1,4,13),(2,5,14)]
    for old,neg,mate in pairs:
        for j in range(mate+1,16):
            v=raw[j][mate]*b[neg]/b[mate]
            raw[j][neg]+=v
            raw[j][old]-=v
            eq(raw[j][neg]/b[neg]-raw[j][mate]/b[mate])
            eq(raw[j][neg]+raw[j][old]-plain[j][old])
    for row,y in zip(raw,YY):eq(sum(row,z)-y)
    # Check all original words, not only the feature table.
    def words(n,L0,L1,p):
        if n:
            for x,y in zip(L0,L1):eq(x-y)
            for j in range(3):eq(L1[j]-L1[j+3])
            co=[g[i]*(L1[6+i]-ev(p,Y[i],z))for i in range(9)]
            if n<=2:
                for v in co:eq(v)
            else:
                k=n-2
                B=linterp(Y[:k],co[:k],Q,guard)
                for y,w in zip(Y,co):eq(ev(B,y,z)-w)
        if n==4:return 1
        return 1+words(n+1,[x*y for x,y in zip(L0,YY)],[x*y for x,y in zip(L1,YY)],[z]+p)+words(
             n+1,[dot(v,L0,z)for v in plain],[dot(v,L1,z)for v in raw],[z]+[x/(j+1)for j,x in enumerate(p)])
    assert words(0,[o]*16,[o]*16,[o])==31
    if verbose:print('Original 31 reverse words with active zero after first nonzero; live s→0→t, degree 2/3/4 paid')
    R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
    p0=R/'erk12-f8-separated-endpoint-ten'/'verify.py'
    assert sha256(p0.read_bytes()).hexdigest()=='2237b6797207106bf874742c69b887a1a0a650358b8997b9a21e4721d9ce3b9d'
    h=runpy.run_path(str(p0)); F,D,*_=h['forward']()
    F=[[Q(x)for x in row]for row in F];D=[[Q(x)for x in row]for row in D]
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
    if verbose:print('Actual signed 24→20, 4 full row folds, distinct chronology and both physical interleaved relay taps')
    return A,bb
if __name__=='__main__':physical()
