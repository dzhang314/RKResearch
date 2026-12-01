"""Five old quadratic rows, literal one-endpoint fold, original first withheld tree."""
from fractions import Fraction as F
from pathlib import Path
from os import environ
import json
from verify import I,ev,ip,mul,nodal,boxes,data,dot
ROOT=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))

def eye(i,n):
    return [I(int(i==j))for j in range(n)]
def mat_solve(M,bs):
    n=len(M)
    A=[[*r,*s]for r,s in zip(M,bs,strict=True)]
    for j in range(n):
        i=next(i for i in range(j,n)if A[i][j].sign())
        A[i],A[j]=A[j],A[i];u=A[j][j]
        A[j]=[x/u for x in A[j]]
        for i in range(n):
            if i!=j:
                t=A[i][j];A[i]=[x-t*y for x,y in zip(A[i],A[j],strict=True)]
    return [r[n:]for r in A]
def pad(a,n):
    return a+[I(0)]*(n-len(a))
def s(a,b):return [x*b for x in a]
def plus(a,b):return [x+y for x,y in zip(a,b,strict=True)]
def fput(D,x,kind):
    t=[x**(i+kind)/(i+1 if kind else 1)for i in range(len(D))]
    return [dot(t,z)for z in zip(*D)]
def K(nodes,y):
    cc=[]
    for i,x in enumerate(nodes):
        n=nodal(q for j,q in enumerate(nodes)if i!=j)
        cc.append(ev(ip(n),y)/ev(n,x))
    return cc
def old(a,b,rho,r):
    w=K([I(0),a,b],rho)
    assert w[-1].sign()
    t=rho**3/(6*a*w[-1])
    A=[[],[a],[b-t,t],w]
    c=[I(0),a,b,rho]
    d=[I(0),-a*a/2,t*a-b*b/2,I(0)]
    M=[[I(1)]*4,c,[x*x for x in c],d]
    Z=mat_solve(M,[[r],[r*r/2],[r**3/3],[I(0)]])
    A.append([v[0]for v in Z])
    cs=[I(0),rho,r]
    ans=[[I(0)for _ in range(5)]for _ in range(3)]
    for i,p in zip((0,3,4),cs,strict=True):
        n=nodal(x for x in cs if (x-p).sign())
        for j,b0 in enumerate(n):ans[j][i]=b0/ev(n,p)
    assert t.sign() and d[1].sign()
    return A,ans
def run():
    q,Y,mass=boxes()
    lob=(1,2,3,4,5,6,7)
    d=data(Y,mass,q,lob,7,5)
    labels=[0,2,3,7,5]
    R,D=old(Y[2],Y[3],Y[7],Y[5])
    # Actual cubic payment uses just the first true scalar receiver.
    chronology=[0,*lob]
    weights=[I(1)]*5+[I(-1)]*5+[mass[i]for i in chronology]
    L=R+[pad(v,5+i)for i,v in enumerate(R)]
    q0=pad(s(fput(D,Y[1],0),-1),18)
    q0[11]=I(1)
    for j,i in enumerate(labels):
        if i==1:q0[j]+=1/mass[1];q0[5+j]-=1/mass[1]
    for i in chronology:
        r0=pad(fput(D,Y[i],1),18)
        if i>=2:r0=plus(r0,s(q0,d['g'][i-1]/mass[i]))
        assert all(x.l==x.u==0 for x in r0[len(L):])
        L.append(r0[:len(L)])
    letter=[Y[i]for i in labels]*2+[Y[i]for i in chronology]
    f=json.loads((ROOT/'erk-continuous-five-eight'/'prefix.json').read_text())
    A=[[I(x)for x in row]for row in f['A']]
    DF=[[I(x)for x in row]for row in f['Pi']]
    assert all((u-v).l==(u-v).u==0 for u,v in zip(fput(DF,I(1),1),pad(A[-1],8)))
    arr=[sum(row,I(0))for row in A];ts=[]
    for j in range(17,-1,-1):
        x=1-letter[j]
        out=[weights[i]*L[i][j]/weights[j]for i in range(17,j,-1)]
        a=fput(DF,x,1)
        for v,z in zip(out,ts,strict=True):a=plus(a,s(fput(DF,z,0),-v))
        A.append(a+out);arr.append(x);ts.append(x)
    raw=lambda j:8+17-j
    alias={raw(10):7}
    for k,lab in enumerate(labels):
        v=raw(10+lab);alias[raw(5+k)]=alias.get(v,v)
    ff=[k for k in range(26)if k not in alias]
    assert len(A)==26 and len(alias)==6 and len(ff)==20
    def fold(v):
        return [v[i]+sum((v[j]for j,t in alias.items()if t==i),I(0))for i in ff]
    Ab=[fold(pad(A[i],26))for i in ff]
    B=fold([I(0)]*8+list(reversed(weights)))
    C=[arr[i]for i in ff]
    assert all(z.l==z.u==0 for i,row in enumerate(Ab)for z in row[i:])
    gaps=[]
    for i,row in enumerate(Ab):
        for j in range(i):
            if (C[i]-C[j]).sign():continue
            P=[min(abs(v.l),abs(v.u))for k,p in enumerate(row)if (v:=p-Ab[j][k]).sign()]
            assert P,(ff[i],ff[j])
            gaps.append(max(P))
    assert gaps and min(gaps)>F(1,10**7)
    phi=[x**4*dot(r,[q**5 for q in C])for x,r in zip(C,Ab,strict=True)]
    e=dot(B,phi)-F(1,66)
    assert e.sign()
    print('true 26→20 strict folds with no hidden duplicate physical row')
    print('original size-eleven residual bPhi−1/66 (four leaves, size-six bush):',e)
    print('PASS: genuine physical d≤3 entrance; this chosen cubic payment is not order eleven')
if __name__=='__main__':run()
