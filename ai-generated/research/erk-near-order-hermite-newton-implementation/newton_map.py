"""Exact Newton algebra transport and three causally equivalent polynomial RK maps."""
from pathlib import Path
import sys,importlib.util
from functools import lru_cache
from math import prod
import gmpy2 as G
import sympy as S
Q=G.mpq
HERE=Path(__file__).resolve().parent
# Source packets are siblings when published; local draft fallback.
RESEARCH=HERE.parent if (HERE.parent/'erk-near-order-balanced-hermite-confluent').exists() else HERE.parents[1]/'rk-main/ai-generated/research'
HERMITE=RESEARCH/'erk-near-order-balanced-hermite-confluent'
PANEL=RESEARCH/'erk-accuracy-equal-stability-polynomial-high-orders'
sys.path.insert(0,str(PANEL))
from rkstep import Program
from core import weights,fac,trees

@lru_cache(None)
def extmod():
    sp=importlib.util.spec_from_file_location('hermite_extension',HERMITE/'extensions/verify.py')
    m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
    return m

def q(x):return Q(str(x))

def mulpoly(a,b):
    z=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:z[i+j]+=x*y
    return z

def structure(nodes):
    """Sparse multiplication coefficients in monic Newton basis, no node divisions."""
    off=nodes[0];xs=[v-off for v in nodes];n=len(xs)
    pol=[[Q(1)]]
    for v in xs:pol.append(mulpoly(pol[-1],[-v,Q(1)]))
    mod=pol[-1];Sout=[[]for _ in range(n)]
    for i in range(n):
        for j in range(n):
            x=mulpoly(pol[i],pol[j])
            x+= [Q(0)]*max(0,n-len(x))
            for k in range(len(x)-1,n-1,-1):
                a=x[k]
                if a:
                    for l in range(n+1):x[k-n+l]-=a*mod[l]
            assert not any(x[n:]);x=x[:n]
            out=[Q(0)]*n
            for k in range(n-1,-1,-1):
                a=x[k];out[k]=a
                if a:
                    for l,v in enumerate(pol[k]):x[l]-=a*v
            assert not any(x)
            for k,v in enumerate(out):
                if v:
                    assert i<=k and j<=k,('causal filtration',nodes,i,j,k)
                    Sout[k].append((i,j,v))
    # Independently check each basis product on every physical node.
    for i in range(n):
        for j in range(n):
            for x in xs:
                val=lambda k:prod((x-y for y in xs[:k]),start=Q(1))
                rhs=sum((v*val(k)for k,z in enumerate(Sout)for a,b,v in z if a==i and b==j),Q(0))
                assert val(i)*val(j)==rhs
    return tuple(tuple(z)for z in Sout)

def rowmat(A):
    return tuple(tuple((j,q(A[i,j]))for j in range(i)if A[i,j])for i in range(A.rows))
def rowvec(b):return tuple((j,q(x))for j,x in enumerate(b)if x)

@lru_cache(None)
def base(p):
    ext=extmod()
    if p%2==0:
        A,b,bl=ext.two_interior(p)
        return A,b,None,None,tuple(bl),bl[0]-1
    A,b,A1,b1=ext.odd_lift(p)
    r=(p-1)//2
    return A,b,A1,b1,(r,1,r),2*r-3

def table(p,k):
    """Return exact intended raw, transformed and algebra representations."""
    A,b,A1,b1,bl,pole=base(p)
    eps=S.Rational(1,2**k)
    r=bl[0]
    if p%2==0:nds=[[i*eps for i in range(r)],[S.Rational(-1)],[S.Rational(2)],[1+i*eps for i in range(r)]]
    else:
        A=A+eps*A1;b=b+eps*b1
        nds=[[i*eps**2 for i in range(r-1)]+[-eps],[S.Rational(1,4)],[1+eps]+[1+i*eps**2 for i in range(r-1)]]
    T=S.eye(p);offsets=[];ix=[];off=0
    tensor=[]
    for bi,ns in enumerate(nds):
        m=len(ns);offsets.append(off);tensor.append(structure(tuple(map(q,ns))))
        assert len(set(ns))==m
        for i in range(m):
            ix.append((bi,off,i))
            for j in range(m):
                T[off+i,off+j]=prod(ns[i]-ns[l]for l in range(j))if j<=i else 0
        off+=m
    assert off==p
    raw=T*A*T.inv();rb=b*T.inv()
    assert all(raw[i,j]==0 for i in range(p)for j in range(i,p))
    assert list(raw*S.ones(p,1))==sum(nds,[])
    # Sparse lower raw/sample matrices; T rows include diagonal.
    rawA=rowmat(raw);rawb=rowvec(rb);hatA=rowmat(A);hatb=rowvec(b)
    Tr=tuple(tuple((j,q(T[i,j]))for j in range(i+1)if T[i,j])for i in range(p))
    Tinv=T.inv()
    M=max(Q(1),*(abs(x)for row in rawA for j,x in row),*(abs(x)for j,x in rawb))
    Mhat=max(Q(1),*(abs(x)for row in hatA for j,x in row),*(abs(x)for j,x in hatb))
    Mmult=max(Q(1),*(abs(x)for block in tensor for row in block for _a,_b,x in row))
    invnorm=max(sum(abs(q(Tinv[i,j]))for j in range(p))for i in range(p))
    return dict(p=p,k=k,pole=pole,blocks=tuple(bl),ix=tuple(ix),raw=(rawA,rawb),
                sample=(hatA,hatb,Tr),algebra=(hatA,hatb,tuple(tensor)),
                M=M,Mhat=Mhat,Mmult=Mmult,Tinv=invnorm)

def dense_raw(tab):
    A,b=tab['raw'];p=len(A);rows=[]
    for i,row in enumerate(A):
        z=[Q(0)]*i
        for j,a in row:z[j]=a
        rows.append(tuple(z))
    v=[Q(0)]*p
    for j,a in b:v[j]=a
    return tuple(rows),tuple(v)

def cast(rep,mode,converter):
    A,b=rep[:2]
    aa=tuple(tuple((j,converter(x))for j,x in row)for row in A)
    bb=tuple((j,converter(x))for j,x in b)
    if mode=='raw':return aa,bb
    t=rep[2]
    if mode=='sample':return aa,bb,tuple(tuple((j,converter(x))for j,x in row)for row in t)
    return aa,bb,tuple(tuple(tuple((i,j,converter(x))for i,j,x in row)for row in block)for block in t)

def roundrep(rep,mode,bits):
    with G.context(precision=bits):return cast(rep,mode,lambda x:Q(G.mpfr(x)))

class Guard(Exception):pass
LIMIT=G.mpz(2)**1024

def guarded(v):
    # Supports both MPFR and exact MPQ tests.
    if any(not G.is_finite(x)or abs(x)>LIMIT for x in v):raise Guard('value magnitude > 2^1024 or nonfinite')

def lin(row,values,d,z):
    out=[z]*d
    for j,a in row:
        q=values[j]
        for i in range(d):out[i]+=a*q[i]
    return out

def algebra_coordinate(P,vals,structure,k,zero):
    """Evaluate the frozen scalar operation DAG in the truncated Newton block."""
    n=k+1
    z=(zero,)*n
    t=vals+[z]
    for op,*args in P.ops[P.d+1:]:
        if op=='const':r=(args[0]+zero,)+z[1:]
        else:
            a=t[args[0]]
            if op=='neg':r=tuple(-x for x in a)
            else:
                b=t[args[1]]
                if op=='add':r=tuple(x+y for x,y in zip(a,b))
                elif op=='sub':r=tuple(x-y for x,y in zip(a,b))
                elif op=='div':
                    assert not any(b[1:])and b[0]
                    r=tuple(x/b[0]for x in a)
                else:
                    assert op=='mul'
                    out=[]
                    for terms in structure[:n]:
                        s=zero
                        for i,j,c in terms:
                            x=a[i]*b[j]
                            if c!=1:x*=c
                            s+=x
                        out.append(s)
                    r=tuple(out)
        t.append(r)
    return tuple(t[i][k]for i in P.outputs)

def run(rep,mode,ix,P,y,dt,guard=True):
    """Return increment, before final state-storage rounding."""
    assert not P.has_time
    A,b=rep[:2];d=len(y);zero=type(y[0])(0);zero_y=(zero,)*d
    K=[];Y=[]
    for i,row in enumerate(A):
        bi,off,k=ix[i];base=y if mode=='raw'or k==0 else zero_y
        if row:
            z=lin(row,K,d,zero);Y0=tuple(x+dt*a for x,a in zip(base,z))
        else:Y0=base
        if guard:guarded(Y0)
        Y.append(Y0)
        if mode=='raw':v=P.calc(zero,Y0)
        elif mode=='sample':
            T=rep[2][i]
            physical=tuple(lin(T,Y,d,zero))
            if guard:guarded(physical)
            v=P.calc(zero,physical)
            if k:
                assert T[-1][0]==i and T[-1][1]
                z=lin(T[:-1],K,d,zero)
                v=tuple((a-b)/T[-1][1]for a,b in zip(v,z))
        else:
            vals=[tuple(Y[off+j][l]for j in range(k+1))for l in range(d)]
            v=algebra_coordinate(P,vals,rep[2][bi],k,zero)
        if guard:guarded(v)
        K.append(v)
    z=lin(b,K,d,zero);v=tuple(dt*x for x in z)
    if guard:guarded(v)
    return v

def opcount(tab,mode,P):
    """Scalar add/sub/mul/div/neg counts in the actual fixed loop, ignoring memory/cast."""
    A,b=tab[mode][:2];d=P.d
    nrhs=sum(op not in ('input','const')for op,*_ in P.ops)
    count=2*d*len(b)+d
    for i,row in enumerate(A):
        bi,off,k=tab['ix'][i]
        count+=2*d*len(row)+(2*d if row else 0)
        if mode=='raw':count+=nrhs
        elif mode=='sample':
            tr=tab[mode][2][i];count+=2*d*len(tr)+nrhs
            if k:count+=2*d*len(tr[:-1])+2*d
        else:
            struct=tab[mode][2][bi]
            mulcost=sum(2+(c!=1)for row in struct[:k+1]for _i,_j,c in row)
            count+=sum(mulcost if op=='mul' else (k+1)for op,*_ in P.ops if op not in ('input','const'))
    return count

def maxres(tab):
    p=tab['p'];T=dense_raw(tab);W=weights(T,p)
    return max(abs(fac(t)*v-1)for k,row in enumerate(W,1)for t,v in zip(trees(k),row))
