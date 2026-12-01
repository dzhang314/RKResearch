"""Actual 27-to-20 fold and absence of a hidden extra fusion at the certified entrance."""
from fractions import Fraction as F
from pathlib import Path
from os import environ
import json,runpy
from scalar import I,A as AL,B,J5,J6,Q,ev,deriv,R,int1,int2,h2,verify
ROOT=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
def polyring(p,args):
    z=I(0)
    for mon,c in p.items():
        v=I(F(int(c.numerator),int(c.denominator)))
        for i,k in zip(args,mon):v=v*i**k
        z=z+v
    return z
def rat(p,args):
    return polyring(p.numer,args)/polyring(p.denom,args)
def mv(a,b):
    return sum((u*v for u,v in zip(a,b)),I(0))
def intAt(D,x):
    return [mv([x**(i+1)/(i+1)for i in range(len(D))],r)for r in zip(*D)]
def rowAt(D,x):
    return [mv([x**i for i in range(len(D))],r)for r in zip(*D)]
def pad(a,n):
    assert len(a)<=n
    return list(a)+[I(0)]*(n-len(a))
def scale(a,s):return [v*s for v in a]
def plus(a,b):return [x+y for x,y in zip(a,b,strict=True)]
def s1(y,r):return y*y*(y-r)**2

def run():
    rts=verify()
    alpha=I(AL,B)
    Y=[I(0)]+rts
    r,v,l=Y[3],Y[4],Y[6]
    arev,brev=Y[5],Y[4]
    labels=[0,5,4,3,3,6]
    order=[0,6,4,1,2,3,5]
    assert sorted(order)==list(range(7)) and labels[-1]==order[1]
    a,b,m=arev/r,brev/r,l/r
    old=runpy.run_path(str(ROOT/'erk12-twenty-f8-dense-five-finite'/'old_plane.py'))
    Lold=[[r*rat(t,(a,b,m))for t in row]for row in old['A']]
    DR=[[rat(t,(a,b,m))/r**i for t in row]for i,row in enumerate(old['D'])]
    mu=F(1,2561328)
    lam=[(F(1,12012)-alpha/2772)/Q(I(0),alpha)]
    lam.extend(mu/(x*ev(J5,x)*(ev(deriv(J6),x)+alpha*ev(deriv(J5),x)))for x in Y[1:])
    assert all(w.l>0 for w in lam)
    weight=[I(1)]*6+[I(-1)]*6+[lam[i]for i in order]
    L=Lold+[pad(z,6+i)for i,z in enumerate(Lold)]
    def innovation(i):
        k=pad(scale(rowAt(DR,Y[i]),-1),19)
        k[12+order.index(i)]=I(1)
        for j,p in enumerate(labels):
            if p==i:k[j]+=1/lam[i];k[j+6]-=1/lam[i]
        return k
    kl=-int1(l,r)/R(l)
    km=-int2(l,r,l)/R(l)
    for i in order:
        q=pad(intAt(DR,Y[i]),19)
        if i not in (0,6):
            t=Y[i]
            cv=I(0) if i==4 else (int2(t,r,l)+km*R(t))/h2(v,r,l)
            cl=(int1(t,r)+kl*R(t)-cv*s1(v,r))/s1(l,r)
            q=plus(q,scale(innovation(6),cl))
            if i!=4:q=plus(q,scale(innovation(4),cv))
        assert all(x.l==x.u==0 for x in q[len(L):])
        L.append(q[:len(L)])
    letter=[Y[i]for i in labels]*2+[Y[i]for i in order]
    fct=json.loads((ROOT/'erk-continuous-five-eight'/'prefix.json').read_text())
    A=[[I(x)for x in row]for row in fct['A']]
    DF=[[I(x)for x in row]for row in fct['Pi']]
    assert all((u-v).l==(u-v).u==0 for u,v in zip(intAt(DF,I(1)),pad(A[-1],8)))
    clocks=[sum(z,I(0))for z in A]
    suffix_cl=[]
    for j in range(18,-1,-1):
        c=1-letter[j]
        rr=[weight[i]*L[i][j]/weight[j]for i in range(18,j,-1)]
        q=intAt(DF,c)
        for i,t in zip(suffix_cl,rr,strict=True):
            if t.l!=0 or t.u!=0:q=plus(q,scale(rowAt(DF,i),-t))
        A.append(q+rr);suffix_cl.append(c);clocks.append(c)
    raw=lambda j:8+18-j
    aliases={raw(12):7}
    for j,label in enumerate(labels):
        tgt=raw(12+order.index(label))
        aliases[raw(6+j)]=aliases.get(tgt,tgt)
    assert len(A)==27 and len(aliases)==7
    keep=[i for i in range(len(A))if i not in aliases]
    assert len(keep)==20
    def projected(i):
        q=pad(A[i],27)
        return [q[j]+sum((q[k]for k,t in aliases.items()if t==j),I(0))for j in keep]
    O=[projected(i)for i in keep]
    assert all(x.l==x.u==0 for i,row in enumerate(O)for x in row[i:])
    allowance=[]
    for u in range(20):
        i=keep[u]
        for v in range(u):
            j=keep[v]
            if (clocks[i]-clocks[j]).sign():continue
            radii=[min(abs(t.l),abs(t.u))for a,b in zip(O[u],O[v],strict=True)
                   if (t:=a-b).sign()]
            assert radii,(i,j)
            allowance.append((i,j,max(radii)))
    assert allowance
    same_l=sorted((raw(5),raw(12+order.index(6))),reverse=True)
    assert any([i,j]==same_l for i,j,t in allowance)
    print('exact strict 27→20 candidate relay; physical intended aliases',sorted(aliases.items()))
    print('equal/overlapping clocks distinguished by original physical coefficients:',
          [(i,j)for i,j,t in allowance])
    lo=min(t for i,j,t in allowance)
    assert lo>F(1,10**5)
    print('minimum certified chosen coefficient gap > 1/100000')
    print('PASS: no accidental fusion; old mixed clock = first receiver is not same stage')
if __name__=='__main__':run()
