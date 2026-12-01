"""A literal terminal shared r: no unshared row can use the nominal r column."""
import os,sys
from pathlib import Path
from hashlib import sha256
from itertools import permutations
dep=Path(os.environ.get("RK_DEPENDENT_PACKET",str(Path(__file__).resolve().parent.parent/"erk12-f8-four-shared-dependent-eleven")))
assert sha256((dep/"MANIFEST.sha256").read_bytes()).hexdigest()=="39b87e8043a1bb257183ca57648750aaab04611ede6ed041935ba363121372da"
assert sha256((dep/"ingress.py").read_bytes()).hexdigest()=="aa3dd394fd93f070562eb5b211c5a16226447165b86e72883303850c2498d837"
sys.path.insert(0,str(dep))
from ingress import *

def make(sort=None, verbosity=True, diagnostic=False):
    L,D,U,V,mu,mp,mt,kr,Zp,Zt,w,y,livei=ingress()
    assert mu[6]!=AZ, 'physical first-six true cubic data must be full'
    n=17
    sort=[0,1,3,4,5,6,7,2] if sort is None else list(sort)
    assert sort[:2]==[0,1] and sort[-1]==2
    rn={i:7+j for j,i in enumerate(sort)}
    rawslots=[0,1,2,6,7,8,14]
    assert rawslots[-1]==rn[2]
    h=[[ww*E([cast(v)for v in f],1-t)for ww,t in zip(w,y)]for f in HH]
    ids=sort[2:]
    un=ids[:-1]
    pairs=[(i,j)for k,i in enumerate(ids)for j in un[:k]]
    assert len(pairs)==15
    card=lambda i:[E(v,y[i])for v in zip(*D)]
    # This actual compact causal base never has its own or a future r column.
    base3={}
    act={}
    for i in ids:
        base=plus(plus([E(J(v),y[i])for v in zip(*D)],mp,Zp[i]),mt,Zt[i])
        factor=-base[-1]/mu[-1]
        base3[i]=plus(base,mu,factor)
        assert base3[i][-1]==AZ
        act[i]=plus([-x for x in card(i)],mu,card(i)[-1]/mu[-1])
        assert act[i][-1]==AZ
    assert base3[2]==extend(L[6],7)
    M=[];rhs=[]
    for word,f in V.items():
        ob=U[word][0];phi=U[word][1];lead=U[word[1:]][0]
        err=[AZ]*8 if word[0]=='Y' else [z*qdot(mp,lead)+v*qdot(mt,lead)for z,v in zip(Zp,Zt)]
        D0=[AZ,AZ]+[AZ]*6
        for i in ids:
            D0[i]=qdot(base3[i],ob)-E(J(phi),y[i])
        # Both early paid rows are not part of the compact solve; read them literally.
        D0[0]=(qdot(L[3],ob)+qdot(L[4],ob))/2-E(J(phi),y[0])
        D0[1]=qdot(L[5],ob)-E(J(phi),y[1])
        v={j:E(phi,y[j])+err[j]+qdot(act[j],ob)for j in un}
        for hh in h:
            M.append([hh[i]*v[j]for i,j in pairs])
            rhs.append(-qdot(hh,D0))
    nr=arank(M);ar=arank([r+[a]for r,a in zip(M,rhs)])
    if diagnostic or nr!=ar:return nr,ar
    rr,Ga=lin(M,rhs)
    assert rr==nr
    if verbosity: print('terminal r, exact physical H rank / variables / index schedule',rr,len(pairs),sort,flush=True)
    raw_G=[extend(row,n) for row in L[:3]*2]+[vec(extend(L[j],7),rawslots,n)for j in [3,4,5]]
    for i in ids:
        row=vec(base3[i],rawslots,n)
        for (z,j),v in zip(pairs,Ga):
            if z!=i:continue
            row=plus(row,vec(act[j],rawslots,n),v)
            row[rn[j]]+=v
        raw_G.append(row)
    ep=scalar_rule()
    raw_G.extend([vec([E(J(v),AO)for v in zip(*D)],rawslots,n),[AZ]*n])
    raw_weights=[AO]*3+[-AO]*3+[w[0]/2,w[0]/2]+[w[i]for i in sort[1:]]+[ep[-1],ep[0]]
    Yraw=[YY[i]for i in (0,1,2)*2]+[y[0]]+[y[i]for i in sort]+[AO,AZ]
    cmap=[16,rn[livei.index(1)],rn[livei.index(2)]]
    assert len(Yraw)==n==len(raw_G)==len(raw_weights)
    for row in raw_G[6:]:
        for i,j in enumerate(cmap):
            v=row[j]/raw_weights[j];row[i]+=v;row[i+3]-=v
    assert [sum(row,AZ)for row in raw_G]==Yraw
    assert all(not any(row[i:]) for i,row in enumerate(raw_G))
    assert all(not any(row[-2:])for row in raw_G)
    assert all(row[j]/raw_weights[j]==row[i+3]/raw_weights[i+3]for row in raw_G for i,j in enumerate(cmap))
    # Verify literal lower and H moments again from independent raw L/Y recursion.
    W={():([AO]*n,[AO])}
    pool=lambda v:[(v[6]+v[7])/2]+[v[rn[i]]for i in range(1,8)]
    for j in range(1,6):
        for word in product('LY',repeat=j):
            v,f=W[word[1:]]
            W[word]=([qdot(row,v)for row in raw_G],J(f))if word[0]=='L' else ([x*a for x,a in zip(Yraw,v)],[AZ]+f)
            v,f=W[word]
            e=plus(pool(v),[E(f,t)for t in y],-AO)
            assert v[:3]==v[3:6]
            if j<=4:assert [v[i]for i in rawslots]==U[word][0]
            if j<=3:assert not any(e)
            if j==5 and word[0]=='L':assert all(qdot(a,e)==AZ for a in h)
    assert any(raw_G[14][rn[i]]!=AZ for i in un)
    raw=list(F);wb=[AZ]*8
    X=[1-v for v in Yraw]
    for i in range(n-1,-1,-1):
        js=list(range(n-1,i,-1))
        tail=[raw_weights[j]*raw_G[j][i]/raw_weights[i] for j in js]
        head=[E(J(v),X[i])-qdot(tail,[E(v,X[j])for j in js])for v in zip(*DF)]
        raw.append(head+tail);wb.append(raw_weights[i])
    ix=lambda i:8+n-1-i
    alias={ix(3+i):ix(j)for i,j in enumerate(cmap)}
    alias.update({ix(15):0,ix(16):7})
    A=[];b=[];iso={}
    for i,row in enumerate(raw):
        assert len(row)==i
        new=[AZ]*len(A)
        for j,v in enumerate(row):new[iso[j]]+=v
        if i in alias:
            iso[i]=iso[alias[i]]
            assert new==extend(A[iso[i]],len(new)),i
            b[iso[i]]+=wb[i]
        else:
            assert all(new!=extend(a,len(new))for a in A)
            iso[i]=len(A);A.append(new);b.append(wb[i])
    assert len(A)==20 and iso[ix(14)]==8
    print('terminal r: literal 25→20 with all five merges; every earlier physical reverse row has exactly zero r entry',flush=True)
    return A,b

if __name__=="__main__":
    if "--diagnostic" in sys.argv:
        print(make(diagnostic=True))
    else:
        g=make()
        if isinstance(g[0],int):print('rank,augmented',g)
        else:replay(*g)
