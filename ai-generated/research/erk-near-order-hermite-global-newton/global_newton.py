#!/usr/bin/env python3
"""Global confluent Newton basis, exact h-scaled causal algebra."""
from pathlib import Path
import sys,math
from functools import cache
import gmpy2 as G
Q=G.mpq;HERE=Path(__file__).resolve().parent
SP=HERE.parent/'erk-near-order-hermite-weighted-mean-splits'
if not SP.exists():SP=HERE.parent/'hermite-parametric-profiles'
sys.path.insert(0,str(SP))
from factorization import spec,one_factory,mm,mvm,norm,dif,lg,lin,cast,stepcheck,HOLD
from parametric import pmul,shift
from newton_map import structure
from holdout import S,verify_domain,AnalyticProgram
from contraction import DomainGuard,guard

def inv_lower(T):
    p=len(T);X=[[Q(0)]*p for _ in range(p)]
    for i in range(p):
        for j in range(i+1):
            X[i][j]=(Q(i==j)-sum((T[i][k]*X[k][j]for k in range(j,i)),Q(0)))/T[i][i]
    return tuple(tuple(x)for x in X)

@cache
def global_table(p,q):
    s,a,ec=spec(p,q);A,b,local=one_factory(p,q,a)
    nodes=(Q(0),)*q+(a,)+(Q(1),)*s
    N=[[Q(1)]]
    for c in nodes[:-1]:N.append(pmul(N[-1],[-c,Q(1)]))
    T=tuple(tuple(shift(poly,nodes[i],k+1)[k]for poly in N)for i,(bi,o,k)in enumerate(local))
    assert all(T[i][i] and not any(T[i][i+1:])for i in range(p))
    Ti=inv_lower(T);X=mm(Ti,mm(A,T));w=tuple(sum(b[i]*T[i][j]for i in range(p))for j in range(p))
    e=tuple(Q(i==0)for i in range(p));c=tuple(Q(i==1)for i in range(p))
    assert mvm(X,e)==c and all(not any(X[i][i:])for i in range(p))
    assert all(X[i][j]==Q(i==j+1,j+1)for j in range(q)for i in range(p))
    assert all(abs(x)<=1 for x in w)
    S=structure(nodes)
    # Full confluent product check, not merely evaluation at repeated clocks.
    def localmul(v,w):return tuple(sum((v[o+j]*w[o+k-j]for j in range(k+1)),Q(0))for bi,o,k in local)
    cols=list(zip(*T));D={}
    for k,row in enumerate(S):
        for i,j,x in row:
            assert max(i,j)<=k<=i+j
            D[i,j,k]=x
    for i in range(p):
        for j in range(p):
            v=tuple(D.get((i,j,k),Q(0))for k in range(p));assert mvm(T,v)==localmul(cols[i],cols[j])
    capo=max(Q(1),*(abs(v)for row in A for v in row),*map(abs,b))
    capn=max(Q(1),*(abs(v)for row in X for v in row),*map(abs,w))
    return dict(p=p,q=q,nodes=nodes,N=N,T=T,Ti=Ti,A=X,b=w,S=S,capOld=capo,capNew=capn)

@cache
def scaled_table(p,q,h,scale=True):
    Z=global_table(p,q);X=Z['A'];b=Z['b'];S=Z['S']
    ell=tuple(min(j,q+1)if scale else 0 for j in range(p))
    A=[]
    for i,row in enumerate(X):
        rr=[]
        for j,a in enumerate(row):
            if a:
                e=1+ell[j]-ell[i];assert e>=0
                rr.append((j,h**e*a))
        A.append(tuple(rr))
    tensor=[]
    for k,row in enumerate(S):
        rr=[]
        for i,j,v in row:
            e=ell[i]+ell[j]-ell[k];assert e>=0
            rr.append((i,j,h**e*v))
        tensor.append(tuple(rr))
    out=tuple((j,h**(1+ell[j])*v)for j,v in enumerate(b)if v)
    # Evaluation rows are for physical base-state guards at each distinct clock.
    nodes=Z['nodes'];vals=[]
    for i,c in enumerate(nodes):
        if i and c==nodes[i-1]:vals.append(None)
        else:vals.append(tuple(h**ell[j]*shift(Z['N'][j],c,1)[0]for j in range(i+1)))
    return tuple(A),out,tuple(tensor),ell,nodes,tuple(vals)

def sqrt0(v,dtype):
    if v<=0:raise DomainGuard('nonpositive square-root branch')
    if dtype is Q:
        n,d=v.numerator,v.denominator
        if not G.is_square(n)or not G.is_square(d):raise ValueError('nonrational square root')
        return Q(G.isqrt(n),G.isqrt(d))
    return G.sqrt(v)

class AlgebraTape:
    """Causal evaluation of one more coefficient in the full Newton algebra."""
    def __init__(self,P,S,dtype):
        self.P=P;self.S=S;self.dtype=dtype;self.z=dtype(0);self.V=[[]for _ in P.ops];self.n=0
        self.ops=0;self.primitive=0
    def push(self,y,t):
        P=self.P;i=self.n;z=self.z;V=self.V;S=self.S[i]
        for j,v in enumerate((*y,t)):V[j].append(v)
        for k,(op,*idx)in enumerate(P.ops[P.d+1:],P.d+1):
            a=V[idx[0]]if op!='const'else None;Z=V[k]
            if op=='const':v=self.dtype(idx[0])if i==0 else z
            elif op=='neg':v=-a[i];self.ops+=1
            elif op=='add':v=a[i]+V[idx[1]][i];self.ops+=1
            elif op=='sub':v=a[i]-V[idx[1]][i];self.ops+=1
            elif op=='mul':
                b=V[idx[1]];v=z
                for j,l,x in S:v+=x*a[j]*b[l];self.ops+=3
            elif op=='div':
                b=V[idx[1]];D=z;L=z
                for j,l,x in S:
                    if l==i:D+=x*b[j];self.ops+=2
                    else:L+=x*b[j]*Z[l];self.ops+=3
                if not D:raise DomainGuard('zero algebra quotient diagonal')
                v=(a[i]-L)/D;self.ops+=2
            elif op=='sqrt':
                if not i:v=sqrt0(a[0],self.dtype);self.primitive+=1
                else:
                    D=L=M=z
                    for j,l,x in S:
                        if j<i and l<i:L+=x*Z[j]*Z[l];self.ops+=3
                        elif j<i and l==i:D+=x*Z[j];self.ops+=2
                        elif j==i and l==i:M=x
                    B=a[i]-L;self.ops+=1
                    if not M:
                        if D<=0:raise DomainGuard('sqrt derivative branch')
                        v=B/(2*D);self.ops+=2
                    else:
                        r=sqrt0(D*D+M*B,self.dtype);self.ops+=3;self.primitive+=1
                        if D>=0:v=B/(D+r)
                        else:v=(r-D)/M
                        self.ops+=2
            else:raise ValueError('unsupported unary operation '+op)
            if self.dtype is not Q:guard(v)
            Z.append(v)
        self.n+=1
        return tuple(V[j][i]for j in P.outputs)

def evaluate(P,sp,t,y,h,p,q,bits=None,scale=True,guards=True):
    A,b,S,ell,nodes,vals=scaled_table(p,q,h,scale)
    dtype=Q if bits is None else G.mpfr
    def run():
        z=dtype(0);d=P.d;ys=tuple(map(dtype,y));tt=dtype(t);hh=dtype(h);zero=(z,)*d
        AA=tuple(tuple((j,dtype(v))for j,v in row)for row in A)
        bb=tuple((j,dtype(v))for j,v in b);U=tuple(tuple((j,k,dtype(v))for j,k,v in row)for row in S)
        tape=AlgebraTape(P,U,dtype);K=[];Y=[];ops=0
        for i,row in enumerate(AA):
            v=ys if not i else zero
            if row:v=tuple(x+a for x,a in zip(v,lin(row,K,d,z)));ops+=2*d*len(row)+d
            Y.append(v)
            if guards and vals[i] is not None and bits is not None:
                vv=vals[i];pv=tuple(sum(dtype(vv[j])*Y[j][k]for j in range(i+1))for k in range(d))
                verify_domain(sp,tt+hh*dtype(nodes[i]),pv)
            tc=tt if i==0 else dtype(h**(1-ell[i]))if i==1 else z
            K.append(tape.push(v,tc))
        out=tuple(lin(bb,K,d,z));ops+=2*d*len(bb)
        if guards and bits is not None:verify_domain(sp,tt+hh,tuple(x+a for x,a in zip(ys,out)))
        return tuple(map(Q,out)),(ops+tape.ops,tape.primitive)
    if bits is None:return run()
    with G.context(precision=bits):return run()

def separated_exact(P,t,y,h,p,q):
    s,a,ec=spec(p,q);A,b,ix=one_factory(p,q,a)
    c=mvm(A,tuple(Q(not k)for bi,o,k in ix));K=[];T=[];d=P.d;zero=(Q(0),)*d
    for i,row in enumerate(A):
        bi,o,k=ix[i]
        if not k:T.append(P.tape())
        v=y if not k else zero
        v=tuple(v[l]+h*sum((row[j]*K[j][l]for j in range(i)),Q(0))for l in range(d))
        K.append(T[bi].push(v,(t if not k else Q(0))+h*c[i],False))
    return tuple(h*sum((b[j]*K[j][l]for j in range(p)),Q(0))for l in range(d))

def exact_checks():
    n=0
    for p in range(2,21):
        for q in set((p//2,p-1)):
            Z=global_table(p,q);print(p,q,'separate/global cap',str(Z['capOld']),str(Z['capNew']),flush=True)
    for i in (0,4,12,19):
        sp=S[i];P=AnalyticProgram(sp)
        assert not any(op in ('sqrt','exp','log','sincos')for op,*x in P.ops)
        y=tuple(map(Q,sp['x0']));h=Q(sp['h'])/2;t=Q(0)
        for p in (6,8):
            for q in (p//2,p-1):
                u=separated_exact(P,t,y,h,p,q)
                a,_=evaluate(P,sp,t,y,h,p,q,None,False,False)
                b,_=evaluate(P,sp,t,y,h,p,q,None,True,False)
                assert u==a==b,(i,p,q)
                n+=1
    print('exact rational local maps agree',n,'cases across separate, global, scaled global bases',flush=True)
if __name__=='__main__':exact_checks()
