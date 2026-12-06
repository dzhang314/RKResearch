#!/usr/bin/env python3
"""Stable scalar-function divided differences in causal scaled Newton algebras."""
from pathlib import Path
import sys
from math import factorial
HERE=Path(__file__).resolve().parent
BAS=HERE.parent/'erk-near-order-hermite-global-newton'
if not BAS.exists():BAS=HERE.parent/'hermite-global-newton'
sys.path.insert(0,str(BAS))
from fast_newton import *

# Exact dyadic upper bound. For positive log arguments, use a complement
# bound if the next power of two equals one. All exact tail counters separate.
def dyadic_upper(r):
    r=Q(r);assert r>=0
    if not r:return r
    e=r.numerator.bit_length()-r.denominator.bit_length();v=Q(2)**e
    if v<r:v*=2
    if r<1 and v>=1:
        d=1-r;e=d.numerator.bit_length()-d.denominator.bit_length();v=Q(2)**e
        if v>d:v/=2
        return 1-v
    assert v>=r
    return v

@cache
def tail_degree(kind,k,rho,bits):
    """One unit-roundoff tail allowance, normalized by exp base/k!, 1/k!, or 1/(k*c**k)."""
    assert kind in ('exp','sincos','log') and k>=1 and rho>=0
    if not rho:return 0,0
    if kind=='log' and rho>=1:raise DomainGuard('log divided differences series radius')
    eps=Q(2)**(-bits);m=1;b=rho*k if kind=='log'else rho
    while True:
        r=rho*Q(m+k,m+1)if kind=='log'else rho/(m+1)
        if r<1 and b<=eps*(1-r):return m-1,m
        m+=1
        if m>20000:raise DomainGuard('analytic divided difference truncation work budget')
        b*=rho*Q(m+k-1,m)if kind=='log'else rho/m

class Counter:
    """Core scalar operations; analytic primitive and tail-selection iterations separate."""
    def __init__(self,dtype):self.dtype=dtype;self.z=dtype(0);self.ops=0;self.primitive=0;self.tail=0;self.maxDegree=0
    def mulc(self,x,c):
        if not c:return self.z
        if c==1:return x
        if c==-1:self.ops+=1;return -x
        self.ops+=1;return x*c
    def dot(self,a,b):
        x=self.z
        for u,v in zip(a,b):x+=u*v;self.ops+=2
        return x

def homogeneous(w,L,C):
    z=C.z;H=[C.dtype(1)]+[z]*L
    for a in w:
        if not a:continue
        for m in range(1,L+1):H[m]+=a*H[m-1];C.ops+=2
    return H

def divided_values(kind,lambdas,base,C,bits):
    """DD at rounded input values, robust analytic limit also at repeated nodes."""
    k=len(lambdas)-1;assert k>=1;dtype=C.dtype;z=C.z
    if kind=='log':
        lo,hi=min(lambdas),max(lambdas)
        if lo<=0:raise DomainGuard('nonpositive log node')
        center=hi
        # Expand at the largest positive value: no alternating cancellation
        # in any of the positive complete homogeneous polynomials.
        rho=dyadic_upper(max(abs((Q(x)-Q(center))/Q(center))for x in lambdas))
        w=[]
        for x in lambdas:w.append((center-x)/center);C.ops+=2
    else:
        center=lambdas[0]
        rho=dyadic_upper(max(abs(Q(x)-Q(center))for x in lambdas))
        w=[]
        for x in lambdas:w.append(x-center);C.ops+=1
    L,B=tail_degree(kind,k,rho,bits);C.tail+=B;C.maxDegree=max(C.maxDegree,L)
    H=homogeneous(w,L,C)
    if kind=='log':
        v=z
        for m in range(L,-1,-1):v+=C.mulc(H[m],dtype(Q(k,k+m)));C.ops+=1
        denom=center
        for _ in range(k-1):denom*=center;C.ops+=1
        denom*=k;C.ops+=1
        v=v/denom;C.ops+=1
        if k%2==0:v=-v;C.ops+=1
        return (v,)
    if kind=='exp':
        v=z
        for m in range(L,-1,-1):v+=C.mulc(H[m],dtype(Q(factorial(k),factorial(k+m))));C.ops+=1
        C.ops+=2
        return (v*base[0]/factorial(k),)
    assert kind=='sincos'
    # Periodic derivative pair, correctly rounded sin_cos at first value.
    s,c=base;phases=((s,c),(c,-s),(-s,-c),(-c,s));C.ops+=4
    v=w=z
    for m in range(L,-1,-1):
        q=C.mulc(H[m],dtype(Q(factorial(k),factorial(k+m))))
        x,y=phases[(k+m)%4];v+=q*x;w+=q*y;C.ops+=4
    C.ops+=2
    return v/factorial(k),w/factorial(k)

class ValueNewton:
    """Row-streamed P_k=prod_{j<k}(v-lambda_j), supported in indices >=k."""
    def __init__(self,C):self.C=C;self.rows=[];self.lam=[];self.col=[]
    def push(self,v,col):
        C=self.C;i=len(self.lam);lam=col[i];row=[C.dtype(i==0)]
        for k in range(1,i+1):
            if lam==self.lam[k-1]or not row[-1]:w=C.z
            else:w=(lam-self.lam[k-1])*row[-1];C.ops+=2
            for j in range(k-1,i):
                u=self.rows[j][k-1];c=col[j]
                if u and c:w+=u*c;C.ops+=2
            row.append(w)
        self.lam.append(lam);self.rows.append(row);self.col=col
        return row

class AnalyticFastTape(FastTape):
    def __init__(self,P,data,dtype):
        super().__init__(P,data,dtype);self.cos={};self.values={};self.dd={};self.tail=0;self.maxDegree=0
    def phi(self,k,kind,a,i):
        if k not in self.values:self.values[k]=ValueNewton(self);self.dd[k]=[]
        W=self.values[k];col=self.column(a[i],W.col,i);row=W.push(a[i],col)
        if not i:
            v=W.lam[0]
            if kind=='exp':base=(G.exp(v),)
            elif kind=='log':
                if v<=0:raise DomainGuard('nonpositive log node')
                base=(G.log(v),)
            else:base=G.sin_cos(v)
            self.primitive+=1;self.dd[k].append(base)
            return base
        base=self.dd[k][0];d=divided_values(kind,W.lam,base,self,G.get_context().precision);self.dd[k].append(d)
        return tuple(self.dot(tuple(v[j]for v in self.dd[k]),row)for j in range(len(d)))
    def push(self,y,t):
        P=self.P;i=self.n;z=self.z;V=self.V
        for j,v in enumerate((*y,t)):V[j].append(v)
        for k,(op,*idx)in enumerate(P.ops[P.d+1:],P.d+1):
            a=V[idx[0]]if op!='const'else None;Z=V[k]
            if op=='const':v=self.dtype(idx[0])if not i else z
            elif op=='cos-of':v=self.cos[idx[0]][i]
            elif op=='neg':v=-a[i];self.ops+=1
            elif op=='add':v=a[i]+V[idx[1]][i];self.ops+=1
            elif op=='sub':v=a[i]-V[idx[1]][i];self.ops+=1
            elif op in ('mul','div'):
                b=V[idx[1]];L=self.column(b[i],self.cols.get(k,()),i);self.cols[k]=L
                if op=='mul':v=self.dot(a,L)
                else:
                    if not L[-1]:raise DomainGuard('zero Newton quotient diagonal')
                    v=(a[i]-self.dot(Z,L))/L[-1];self.ops+=2
            elif op=='sqrt':
                if not i:v=sqrt0(a[0],self.dtype);self.cols[k]=[v];self.primitive+=1
                else:
                    r=self.column(z,self.cols[k],i);d=self.diag[i]
                    B=a[i]-self.dot(Z,r[:-1]);D=r[-1];M=d[-1];self.ops+=1
                    if not M:
                        if D<=0:raise DomainGuard('sqrt derivative branch')
                        v=B/(2*D);self.ops+=2
                    else:
                        w=sqrt0(D*D+M*B,self.dtype);self.ops+=3;self.primitive+=1
                        if D>=0:v=B/(D+w)
                        else:v=(w-D)/M
                        self.ops+=2
                    col=[v]
                    for j in range(1,i+1):
                        if d[j]:col.append(r[j]+self.mulc(v,d[j]));self.ops+=1
                        else:col.append(r[j])
                    self.cols[k]=col
            elif op in ('log','exp','sincos'):
                r=self.phi(k,op,a,i);v=r[0]
                if op=='sincos':
                    if k not in self.cos:self.cos[k]=[]
                    self.cos[k].append(r[1]);guard(r[1])
            else:raise ValueError(op)
            guard(v);Z.append(v)
        self.n+=1
        return tuple(V[j][i]for j in P.outputs)

def analytic_evaluate(P,sp,t,y,h,p,q,bits,scale=True,guards=True):
    A,b,_,ell,nodes,vals=scaled_table(p,q,h,scale);C,D=recurrence_table(p,q,h,scale);dtype=G.mpfr
    with G.context(precision=bits):
        z=dtype(0);d=P.d;ys=tuple(map(dtype,y));tt=dtype(t);hh=dtype(h);zero=(z,)*d
        AA=tuple(tuple((j,dtype(v))for j,v in row)for row in A);bb=tuple((j,dtype(v))for j,v in b)
        coeff=(tuple(tuple((dtype(a),dtype(b))for a,b in row)for row in C),tuple(tuple(map(dtype,row))for row in D))
        tape=AnalyticFastTape(P,coeff,dtype);K=[];Y=[];ops=0
        for i,row in enumerate(AA):
            v=ys if not i else zero
            if row:v=tuple(x+a for x,a in zip(v,lin(row,K,d,z)));ops+=2*d*len(row)+d
            Y.append(v)
            if guards and vals[i]is not None:
                vv=vals[i];pv=tuple(sum(dtype(vv[j])*Y[j][k]for j in range(i+1))for k in range(d));verify_domain(sp,tt+hh*dtype(nodes[i]),pv)
            tc=tt if not i else dtype(h**(1-ell[i]))if i==1 else z
            K.append(tape.push(v,tc))
        out=tuple(lin(bb,K,d,z));ops+=2*d*len(bb)
        if guards:verify_domain(sp,tt+hh,tuple(x+a for x,a in zip(ys,out)))
        return tuple(map(Q,out)),(ops+tape.ops,tape.primitive,tape.tail,tape.maxDegree)


def verify_exact():
    # Polynomial composition through the analytic divided difference identity
    # at exact rational (potentially coinciding) values, independent tensor.
    count=0
    for p in range(2,21):
        for q in sorted(set((p//2,p-1))):
            for scale in (False,True):
                h=Q(3,17);A,b,S,ell,nodes,vals=scaled_table(p,q,h,scale);C,D=recurrence_table(p,q,h,scale)
                # Arbitrary signed coefficients and two controls: all node
                # values equal, all zero except the first nonconstant power.
                for typ in (0,1):
                    v=tuple(Q((-1)**i*(i+3),i+7)if typ==0 or i>=q+1 else Q(i==0)for i in range(p))
                    # typ=1 gives equal prior clock values; force all values
                    # equal by using only last repeated-derivative coefficient.
                    if typ==1:
                        v=tuple(Q(i==0)+Q(i==p-1)if nodes[-1]==nodes[-2]else Q(i==0)for i in range(p))
                    Ct=Counter(Q);W=ValueNewton(Ct);col=[]
                    for i in range(p):
                        c=[v[i]]
                        for j,(u,w)in enumerate(C[i]):c.append(u*col[j]+w*c[-1])
                        W.push(v[i],c);col=c
                    def mul(x,y):return tuple(sum((z*x[j]*y[k]for j,k,z in row),Q(0))for row in S)
                    one=tuple(Q(i==0)for i in range(p));pp=one
                    for k in range(p):
                        assert pp==tuple(W.rows[i][k]if i>=k else Q(0)for i in range(p)),(p,q,scale,typ,k)
                        vv=list(v);vv[0]-=W.lam[k];pp=mul(pp,vv)
                    assert not any(pp)
                    for deg in (p//2,p+3):
                        pp=one
                        for m in range(deg):pp=mul(pp,v)
                        DD=[]
                        for k in range(p):
                            DD.append(homogeneous(W.lam[:k+1],deg-k,Counter(Q))[-1]if k<=deg else Q(0))
                        z=tuple(sum((DD[k]*w for k,w in enumerate(row)),Q(0))for row in W.rows)
                        assert pp==z,(p,q,scale,typ,deg)
                    count+=1
    print('Exact rational value-node product and polynomial functional calculus:',count,'configurations p2..20',flush=True)

if __name__=='__main__':verify_exact()
