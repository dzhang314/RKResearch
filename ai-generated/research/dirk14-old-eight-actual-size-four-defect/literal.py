"""A literal early-defect DIRK and a complete original low-order replay."""
import argparse,json
from pathlib import Path
from fractions import Fraction
from flint import arb_mat
from scalar import A,P,X,Z,O,Q,literal_scalar,unit,nz,dot,sm

def targets():
    here=Path(__file__).resolve().parent
    return here.parent/"dirk13-two-free-copy-eight-bank"/"generic-eight.json"

def push(N,v):
    return [sm(N[i][j]*v[i]for i in range(j,len(N)))for j in range(len(N))]
def Jc(p,c):
    return sm(v*c**(j+1)/(j+1)for j,v in enumerate(p))
def old_rule(file,physicalX):
    y=json.loads(file.read_text())
    old=[1-x for x in physicalX]
    c0=unit(old[1]);r=old[2]/c0
    assert r>1
    def val(a):
        p,d=a
        def ev(f):
            return P([Q(s)for s in f])(r)
        return ev(p)/unit(ev(d))
    c=[c0*val(t)for t in y['c']]
    S=[[c0*val(t)for t in row[:i+1]]for i,row in enumerate(y['A'])]
    D=[[val(t)/c0**j for t in row]for j,row in enumerate(y['D'])]
    assert all((a-b).contains(0)for a,b in zip([c[0],c[5],c[7]],old))
    assert all((sm(row)-clock).contains(0)for row,clock in zip(S,c))
    return c,S,D

def build(file):
    xo,bo,x,b,mark,B,S4,R,Xi,K,L=literal_scalar()
    c=[O-t for t in x]
    F=[B(t)**2 for t in x]
    sig=[-(B*B).derivative()(t)for t in x]
    unit(sig[0])
    BP=[[B(t)*t**j for t in x]for j in range(4)]
    MP=[[(e*A(10)**32)*t**j for t,e in zip(x,mark)]for j in range(3)]
    tests=BP+MP
    N=[[F[i]/sig[0]]+[Z]*i for i in range(12)]
    d0=[v-bi*t for v,bi,t in zip(push(N,b),b,x)]
    N[-1]=[a-v/b[-1]for a,v in zip(N[-1],d0)]
    def D1():
        return [v-bi*t*t/2 for v,bi,t in zip(push(N,[a*t for a,t in zip(b,x)]),b,x)]
    d1=D1()
    gap=unit(x[-2]-x[-1])
    rhs=arb_mat([[-dot(d1,v)/gap] for v in tests])
    pick=(0,1,2,4,5,7,9)
    M=arb_mat([[v[j]for j in pick]for v in tests])
    unit(M.det())
    u=M.solve(rhs)
    for i,j in enumerate(pick):
        v=u[i,0]
        N[-2][j]+=v/b[-2]
        N[-1][j]-=v/b[-1]
    assert all((dot(row,sig)-f).contains(0)for row,f in zip(N,F))
    assert all(dot(row,e).contains(0)for e in MP for row in N)
    assert all((a-w*t).contains(0)for a,w,t in zip(push(N,b),b,x))
    d1=D1()
    assert all(dot(d1,v).contains(0)for v in tests)
    co,Ao,D=old_rule(file,xo)
    decs=list(map(list,zip(*D)))
    E=[[sm(coeff*z**j for j,coeff in enumerate(d))for z in c]for d in decs]
    AL=[[Jc(d,z)-dot(n,e)+mi*d[3]for d,e in zip(decs,E)]+n
        for z,mi,n in zip(c,mark,N)]
    A0=Ao+AL
    w=[bo[0],Z,Z,Z,Z,bo[1],Z,bo[2],*b]
    c=co+c
    assert len(A0)==len(w)==len(c)==20 and all(len(row)==i+1 for i,row in enumerate(A0))
    assert all((sm(row)-t).contains(0)for row,t in zip(A0,c))
    yy=[O-t for t in c]
    for j,raa in enumerate(([Z]*12,d1)):
        raw=push(A0,[p*x**j for p,x in zip(w,yy)])
        dv=[a-p*x**(j+1)/(j+1)for a,p,x in zip(raw,w,yy)]
        assert all((a+d).contains(0)for a,d in zip(dv[:8],[dot(v,raa)for v in E]))
        assert all((a-d).contains(0)for a,d in zip(dv[8:],raa))
    true=[dot(row,[t**3 for t in c])-z**4/4 for row,z in zip(A0,c)]
    assert all((v-e).contains(0)for v,e in zip(true[8:],mark))
    assert sum(nz(v)for v in true[8:])==11
    assert all(true[j].contains(0)for j in (0,5,7,8))
    print("Literal 20 lower-triangular rows and true size-four-input A(c^3) discrepancy at eleven late sites.",flush=True)
    print("All true sigma/three defect-mode restores and D0/D1 placements; seven-column causal correction pivot",pick,flush=True)
    return A0,w,c

def forests(pool,sz,n,i=0):
    if not n:
        yield ()
        return
    for j in range(i,len(pool)):
        s=pool[j]
        if sz[s]>n:break
        for tail in forests(pool,sz,n-sz[s],j):yield (s,*tail)
def trees(n):
    by=[[],[()]]
    sz={():1}
    for j in range(2,n+1):
        pool=[x for a in by for x in a]
        bs=list(forests(pool,sz,j-1))
        by.append(bs)
        sz.update({t:j for t in bs})
    return by,sz

def census(A0,b,c):
    tree,sz=trees(10)
    assert sum(map(len,tree[:10]))==486 and len(tree[10])==719
    v={():[O]*20};act={():c};a={():Fraction(1)}
    first=None;count=0
    def eval_tree(t,k):
        z=[O]*20;f=Fraction(1)
        for s in t:
            f*=a[s]/sz[s]
            if s not in act:act[s]=[dot(r,v[s])for r in A0]
            z=[p*r for p,r in zip(z,act[s])]
        return z,f,dot(b,z)-A(Q(f.numerator,k*f.denominator))
    for k in range(1,11):
        for t in tree[k]:
            v[t],a[t],e=eval_tree(t,k)
            if k<=9:assert e.contains(0)
            if nz(e):
                assert k==10,(k,t,e)
                if first is None:first=t,e
                count+=1
    assert first is not None
    assert first[0]==((),(),tuple([()]*6)),first
    assert A(Q(1202257,10**9)) < first[1] < A(Q(1202258,10**9))
    pool=[t for a0 in tree[:7]for t in a0]
    n=0
    for k in range(1,15):
        for t in forests(pool,sz,k-1):
            _,_,e=eval_tree(t,k)
            assert e.contains(0),(k,t,e)
            n+=1
    print("486 complete original conditions through nine and",n,"max-child-six conditions through fourteen.",flush=True)
    print("Strict order-ten failure with two leaves and size-seven bush; failures in size-ten census",count,flush=True)
    print("Unnormalized first error enclosure:",first[1].str(25),flush=True)
    return count,n

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--old",type=Path,default=targets())
    opt=p.parse_args()
    census(*build(opt.old))
