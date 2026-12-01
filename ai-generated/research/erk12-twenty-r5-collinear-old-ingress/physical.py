"""Exact rational interval check of the horizon-free original physical folds."""
import json
from pathlib import Path
from os import environ
from fractions import Fraction as F
from old import build,boxes,ev,ip,act,dot,I,ROOT

class R(I):
    """Every operation rounds out to a fixed dyadic grid, never inwards."""
    grid=2**210
    def __init__(self,l=0,u=None):
        def floor(v):
            z=F(v)*self.grid
            return F(z.numerator//z.denominator,self.grid)
        self.l,self.u=floor(l),-floor(-F(l if u is None else u))
        assert self.l<=self.u
    @staticmethod
    def co(v):return v if isinstance(v,R) else R(v.l,v.u)if isinstance(v,I)else R(v)
    def __add__(a,b):
        b=R.co(b);return R(a.l+b.l,a.u+b.u)
    __radd__=__add__
    def __neg__(a):return R(-a.u,-a.l)
    def __sub__(a,b):return a+-R.co(b)
    def __rsub__(a,b):return R.co(b)+-a
    def __mul__(a,b):
        b=R.co(b);z=[x*y for x in (a.l,a.u)for y in (b.l,b.u)]
        return R(min(z),max(z))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=R.co(b);assert b.sign()
        return a*R(1/b.u,1/b.l)
    def __rtruediv__(a,b):return R.co(b)/a
    def __pow__(a,n):
        assert n>=0
        o=R(1)
        for _ in range(n):o=o*a
        return o

def pad(w,n):return list(w)+[R(0)]*(n-len(w))
def cs(w,t):return [x*t for x in w]
def plus(a,b):return [x+y for x,y in zip(a,b,strict=True)]
def fput(D,x,k):
    return [dot([x**(i+k)/(i+1 if k else 1)for i in range(len(D))],z)for z in zip(*D)]

def physical(Y,weights,order,labels,L,D,gamma):
    """Literal signed twins, calibrated weighted transpose and output fusion."""
    so=[0,*order]
    W=[R(1)]*5+[R(-1)]*5+[weights[i]for i in so]
    A=L+[pad(v,5+i)for i,v in enumerate(L)]
    def measure(lab):
        p=pad(cs(fput(D,Y[lab],0),-1),18)
        p[10+so.index(lab)]=R(1)
        for k,r in enumerate(labels):
            if r==lab:p[k]+=1/weights[lab];p[5+k]-=1/weights[lab]
        return p
    for i,lab in enumerate(so):
        p=pad(fput(D,Y[lab],1),18)
        if i:
            for j in range(i-1):p=plus(p,cs(measure(order[j]),gamma[i-1][j]))
        assert all(v.l==v.u==0 for v in p[len(A):])
        A.append(p[:len(A)])
    T=[Y[i]for i in labels]*2+[Y[i]for i in so]
    root=Path(environ.get("RK_RESEARCH_DIR",ROOT))
    data=json.loads((root/'erk-continuous-five-eight'/'prefix.json').read_text())
    rows=[[R(x)for x in row]for row in data['A']]
    DF=[[R(x)for x in row]for row in data['Pi']]
    # Independent rational identity at the forward literal output.
    F0=[[F(x)for x in row]for row in data['A']]
    E0=[[F(x)for x in row]for row in data['Pi']]
    assert [dot([F(1,j+1)for j in range(len(E0))],z)for z in zip(*E0)]==F0[-1]+[F(0)]
    coords=[R(sum(row))for row in F0];ts=[]
    for i in range(17,-1,-1):
        x=1-T[i]
        out=[W[j]*A[j][i]/W[i]for j in range(17,i,-1)]
        v=fput(DF,x,1)
        for a,h in zip(out,ts,strict=True):v=plus(v,cs(fput(DF,h,0),-a))
        rows.append(v+out);coords.append(x);ts.append(x)
    raw=lambda i:8+17-i
    alias={raw(10):7}
    for i,j in enumerate(labels):
        q=raw(10+so.index(j));alias[raw(5+i)]=alias.get(q,q)
    keep=[i for i in range(26)if i not in alias]
    assert len(alias)==6 and len(keep)==20 and len(rows)==26
    def fold(q):
        return [q[i]+sum((q[j]for j,k in alias.items()if k==i),R(0))for i in keep]
    AA=[fold(pad(rows[i],26))for i in keep]
    B=fold([R(0)]*8+list(reversed(W)))
    C=[coords[i]for i in keep]
    assert all(v.l==v.u==0 for i,q in enumerate(AA)for v in q[i:])
    for i,row in enumerate(AA):
        for j in range(i):
            if (C[i]-C[j]).sign():continue
            assert any((v-w).sign()for v,w in zip(row,AA[j],strict=True)),(i,j)
    return AA,B,C

def verify():
    q,Y,weights=boxes();q,Y,weights=map(lambda x:list(map(R.co,x)),(q,Y,weights))
    p=build(Y[2],Y[3],Y[5],Y[7],R(F(1,4)))
    order=tuple(range(1,8));labels=[0,2,3,5,7]
    Z=Y[1:]; S=[ev(p['sigma'],z)for z in Z]
    from verify import deriv
    curve=[1/(w*y*(1-y)*ev(deriv(q),y))for w,y in zip(weights[1:],Z,strict=True)]
    k=-ev(ip(p['sigma']),Z[0])/curve[0]
    assert S[0].sign() and k.sign()
    g=[[R(0)]*7 for _ in range(7)]
    for i in range(1,7):
        g[i][0]=(ev(ip(p['sigma']),Z[i])+k*curve[i])/S[0]
    AA,B,C=physical(Y,weights,order,labels,p['A'],p['D'],g)
    # Original four leaves and a size-six bush as the five children of the root.
    E=dot(B,[x**4*v for x,v in zip(C,act(AA,[x**5 for x in C]),strict=True)])-F(1,66)
    assert E.sign()
    print('literal horizon-free 26 to 20 strict physical attachment, all other equal-clock pairs separated')
    print('actual guard sigma(l), cubic carrier scale:',S[0],k)
    print('original size-eleven raw residual, four leaves plus a six-bush:',E)
    print('PASS: genuine lower-order physical ingress, not ordinary order eleven at this sample')
if __name__=='__main__':verify()
