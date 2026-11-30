"""Outward literal read of a genuine unpaid nonflat on the oriented real pole tableau."""
from pole import *
from math import prod
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-thirteen-paid-dormant'))
from head13 import head,oldhead,TT,T3,T4,size

def choose(M,b,rank):
    """A guarded full-rank donor section, with other physical taps zero.
    
    Mathematical consistency of the rectangular target systems is a
    separate exact assertion in README. No interval overlap proves it.
    """
    if not rank:return []
    n=len(M[0]);A=[list(row)+[u]for row,u in zip(M,b,strict=True)]
    inds=[];k=0
    for j in range(n):
        i=next((i for i in range(k,len(A))if I.box(A[i][j]).sign()),None)
        if i is None:continue
        A[i],A[k]=A[k],A[i];v=A[k][j]
        A[k]=[u/v for u in A[k]]
        for r in range(k+1,len(A)):
            v=A[r][j];A[r]=[a-v*b for a,b in zip(A[r],A[k],strict=True)]
        inds.append(j);k+=1
        if k==rank:break
    assert k==rank,(k,rank)
    U0=[I(0)]*n
    for q in range(k-1,-1,-1):
        z=inds[q];U0[z]=A[q][-1]-sum(A[q][j]*U0[j]for j in inds[q+1:])
    return U0

def tree(A,T):
    H={}
    for t in T:
        H[t]=[prod((size(u)*sum(a*b for a,b in zip(row,H[u]))for u in t),start=I(1))for row in A]
    return H
def build(arr=None):
    y,z,w,ord,op=clocks() if arr is None else arr
    base=s.Rational(E.numerator,E.denominator)
    A=[[I(Q(str(x)))for x in row]for row in oldhead(base)]
    B=[I(Q(str(x)))for x in head(base)[6][:5]]
    fc=tree(A,TT)
    x=I(U);e=I(E)
    def H(t,c):return c**size(t)/size(t)
    def tap(a,v):return sum(c*d for c,d in zip(a,v))
    def h(c):return ev(P6,c)/(c-E)
    Ge=ev(P6,E)
    def J0(c):return ev(J,c)/ev(J,E)
    def install(T,target,rank):
        return choose([fc[t]for t in T],[target(t)for t in T],rank)
    A.append(install(T3,lambda t:H(t,x),4));fc=tree(A,TT)
    K={t:linterp(e,x,(tap(A[7],fc[t])-H(t,e))/Ge,
                            (tap(A[8],fc[t])-H(t,x))/h(x))for t in T4}
    A.append(install(T4,lambda t:H(t,y)+h(y)*ev(K[t],y),6));fc=tree(A,TT)
    a={t:tap(B,fc[t])-H(t,e)for t in TT}
    L={}
    for t in TT:
        v=[(tap(A[7],fc[t])-H(t,e)-a[t])/Ge]
        v += [(tap(A[i],fc[t])-H(t,c)-a[t]*J0(c))/h(c)for i,c in zip((8,9),(x,y),strict=True)]
        L[t]=choose([[c**j for j in range(3)]for c in (e,x,y)],v,3)
    for rank,c in zip((8,9),(z,w)):
        A.append(install(TT,lambda t:H(t,c)+a[t]*J0(c)+h(c)*ev(L[t],c),rank))
        fc=tree(A,TT)
    assert len(A)==12
    for i,c in enumerate(ord[4:],12):
        A.append(install(TT,lambda t:H(t,c)+a[t]*J0(c)+h(c)*ev(L[t],c),10)+[I(0)]*(i-12))
    assert len(A)==19 and all(len(row)==i for i,row in enumerate(A))
    pp=[I(Q0),I(0),I(0),I(0)]+list(map(I,family()))+op
    c=[sum(row,I(0))for row in A]
    defect=6*sum(p*tap(row,[v**5 for v in c])for p,row in zip(pp,A,strict=True))-Q(1,56)
    assert defect.sign()
    lo,hi=map(Q,["-0.000282121","-0.000282119"])
    assert lo<defect.lo<=defect.hi<hi
    print('Real literal fail, unary over size-six bush, normalized defect:',
          defect.show(),'; all chronological pivot ranks verified.',flush=True)
    return defect
if __name__=='__main__':build()
