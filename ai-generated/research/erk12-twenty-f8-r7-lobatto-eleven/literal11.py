"""Literal exact 20-stage order-eleven anchor for the rough seventh old row."""
import json,os,sys
from pathlib import Path
from hashlib import sha256
from math import prod
from flint import fmpq,fmpq_poly
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    'erk12-twenty-f8-r7-lobatto-rough-ingress'))
from ingress import (
    ROOT,K,H,J,Z,O,dt,zer,e,pad,plus,scale,minus,ev,intp,transpose,solve,
    span,reverse,nodal,integral,intAt,rowAt,merge,mesh,words,low_projection,
    project_new,test
)
from radical import G

def realized(A,D,depth):
    c=[sum(a,Z)for a in A]
    base=[([O]*len(A),[O])]
    for j in range(1,depth+1):
        base=[u for v,p in base for u in (
          ([dt(a,v)for a in A],intp(p)),([x*y for x,y in zip(c,v)],[Z]+p))]
        yield base

def old_anchor():
    ai,ri,si,li=1,2,4,3
    s,l=mesh[si],mesh[li]
    A,D=reverse(mesh[ai],mesh[ri])
    old,levels=words(A)
    basis,alpha,low,hi=low_projection(old,levels)
    sig={k:minus(old[k][1],[dt(r,old[k][0])for r in D])for k in hi}
    rel={k:project_new(old,basis,alpha,k,s)for k in low+hi}
    eqs=[r[:6]+[Z,-r[6]]for k in low if any(r:=rel[k])]
    eqs.append([O]*6+[Z,s])
    eqs.extend(r[:6]+[-ev(intp(sig[k]),l),-r[6]]for k in hi if (r:=rel[k]))
    ok,rank,work=test(eqs)
    assert ok and rank==7
    W,I=work
    f=[r[7]for r in W]
    a,tau=f[:6],f[6]
    assert all(dt(r,f)==r[7]for r in eqs)
    assert tau and sum(a,Z)==s
    A.append(a)
    low7=[([O]*7,[O])]+[v for L in realized(A,D,3) for v in L]
    lowkeys=['']+[k for lev in levels[1:4] for k in lev]
    tails=dict(zip(lowkeys,(v[0][-1]for v in low7),strict=True))
    assert any(v[-1]!=ev(p,s) for v,p in low7)
    measured=solve([old[k][0]for k in basis],[[tails[k]]for k in basis])
    L=[u[0]for u in measured]
    vc=minus(nodal([Z,Z,O,O]),nodal([Z,O,K(1,2),mesh[ri]]))
    assert len(vc)==5 and vc[-1]==0
    h=ev(intp(vc),l)
    assert h
    poly=scale(vc[:4],1/(tau*h))
    DR=[minus(row,scale(L,x))+[x]for row,x in zip(D,poly,strict=True)]
    assert ev(poly,Z)==ev(poly,O)==0
    data=list(realized(A,DR,4))
    for lev in data[:3]:
      for v,p in lev: assert minus(p,[dt(r,v)for r in DR])==zer(4)
    V=span([minus(p,[dt(r,v)for r in DR])for v,p in data[-1]])
    assert len(V)==1 and not ev(intp(V[0]),l) and ev(V[0],l)
    return A,DR,V[0],li

def literal():
    R,D,f,li=old_anchor()
    data=json.loads((Path(os.environ.get('RK_RESEARCH_DIR',ROOT))/'erk-continuous-five-eight'/'prefix.json').read_text())
    A=[[K(v)for v in row]for row in data['A']]
    DF=[[K(v)for v in row]for row in data['Pi']]
    assert intAt(DF,O)==pad(A[-1],8)
    # Independent real Lobatto orientation: positive radicals G,H,J.
    yy=mesh
    w=[]
    for i,y in enumerate(yy):
        b=nodal(v for j,v in enumerate(yy)if j!=i)
        w.append(integral(b)/ev(b,y))
    assert all(w) and all(dt(w,[y**j for y in yy])==K(1,j+1)for j in range(12))
    order=[0,li]+[i for i in range(1,6)if i!=li]+[6]
    old_labels=[yy.index(sum(r,Z))for r in R]
    L=R+[pad(r,7+i)for i,r in enumerate(R)]
    weights=[O]*7+[-O]*7+[w[i]for i in order]
    def innovation(i):
        v=pad(scale(rowAt(D,yy[i]),-1),21)
        v[14+order.index(i)]=O
        for j,k in enumerate(old_labels):
            if k==i:v[j]+=1/w[i];v[7+j]-=1/w[i]
        return v
    for i in order:
        q=pad(intAt(D,yy[i]),21)
        if i not in (0,li):
            t=ev(intp(f),yy[i])/ev(f,yy[li])
            q=plus(q,scale(innovation(li),t))
            assert t*ev(f,yy[li])==ev(intp(f),yy[i])
        assert not any(q[len(L):]);L.append(q[:len(L)])
    assert all(sum(r,Z)==y for r,y in zip(L,[yy[j]for j in old_labels]*2+[yy[i]for i in order]))
    for j,i in enumerate(old_labels):
        v=7+j;h=14+order.index(i)
        assert all(pad(r,21)[v]/weights[v]==pad(r,21)[h]/weights[h]for r in L)
    assert all(not pad(r,21)[k]for r in L for k in (14,20))
    b=zer(8);cl=[]
    for j in range(20,-1,-1):
        x=O-sum(L[j],Z)
        ts=[weights[i]*L[i][j]/weights[j]for i in range(20,j,-1)]
        q=intAt(DF,x)
        for t,v in zip(ts,cl,strict=True):
            if t:q=minus(q,scale(rowAt(DF,v),t))
        assert sum(q+ts,Z)==x
        A.append(q+ts);b.append(weights[j]);cl.append(x)
    T,b,aliases=merge(A,b)
    assert len(A)==29 and len(T)==20 and len(aliases)==9
    expected={(8+(20-(7+j)),8+(20-(14+order.index(k))))for j,k in enumerate(old_labels)}
    expected|={(8+20-14,7),(8+20-20,0)}
    expected={(j,{8:0,14:7}.get(k,k))for j,k in expected}
    assert set(aliases)==expected,(aliases,expected)
    assert all(len(a)<=i for i,a in enumerate(T))
    print('literal 29→20 folds, all seven signed and both endpoint folded rows',aliases,flush=True)
    return T,b

def field_adapter():
    def q(v):
        return fmpq(v.numerator,v.denominator)
    gen=G+H+J
    coords=[list((gen**i).v)for i in range(9)]
    Cho=solve([[K(v)for v in x]for x in transpose(coords[:8])],[e(i,8)for i in range(8)])
    M=[[q(v.v[0])for v in row]for row in Cho]
    def cv(a):
        av=[q(v)for v in a.v]
        return fmpq_poly([sum((c*y for c,y in zip(row,av)),fmpq(0))for row in M])
    X=fmpq_poly([0,1]);P=X**8-cv(gen**8)
    assert cv(gen)==X and cv(O)==fmpq_poly([1])
    basis=[K([0]*i+[1])for i in range(8)]
    assert all((cv(a)*cv(b))%P==cv(a*b)for a in basis for b in basis)
    return cv,P

def leaf_graft(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in leaf_graft(u):
            yield tuple(sorted(t[:i]+(v,)+t[i+1:]))

def audit(T,b):
    cv,P=field_adapter()
    C=[[cv(v)for v in r]for r in T];b=list(map(cv,b))
    assert len(C)==20
    Z=fmpq_poly(); O=fmpq_poly([1])
    records={}
    layer={()}
    counts=[]
    for k in range(1,13):
      counts.append(len(layer))
      for t in sorted(layer):
        children=[records[u]for u in t]
        n=1+sum(u[0]for u in children)
        d=n*prod(u[1]for u in children)
        assert n==k
        if children:
            v=[prod((u[2][i]for u in children),start=O)%P for i in range(20)]
        else:v=[O]*20
        res=(sum((z*x for z,x in zip(b,v)),Z)%P)-fmpq_poly([fmpq(1,d)])
        if k==12 and not res.is_zero():
            assert counts==[1,1,2,4,9,20,48,115,286,719,1842,4766]
            print('all exact rooted equalities through 11:',sum(counts[:-1]))
            print('first failing size-12 tree in this sorted census:',t)
            print('first failing residual degree:',res.degree())
            return
        assert res.is_zero(),(k,t,res)
        cv1=[sum((z*x for z,x in zip(r,v)),Z)%P for r in C]
        records[t]=(n,d,cv1)
      layer={u for t in layer for u in leaf_graft(t)}
    raise AssertionError('No size-twelve defect detected')

if __name__=='__main__':
    T,b=literal()
    data={"A":[[v.strs()for v in x]for x in T],"b":[v.strs()for v in b]}
    print('canonical exact literal SHA-256:',sha256((json.dumps(data,separators=(",",":"))+"\n").encode()).hexdigest(),flush=True)
    audit(T,b)
