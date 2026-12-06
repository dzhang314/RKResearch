#!/usr/bin/env python3
"""Nonlinear exact-flow special-order identities, not classical RK order claims."""
from factorization import *
from global_check import CASES,run

def algebra(p,q,a):
    A,b,ix=one_factory(p,q,a)
    one=tuple(Q(not k)for bi,o,k in ix)
    def mul(x,y):return tuple(sum((x[o+j]*y[o+k-j]for j in range(k+1)),Q(0))for bi,o,k in ix)
    def av(x):return tuple(sum((u*v for u,v in zip(row,x)),Q(0))for row in A)
    def bv(x):return sum((u*v for u,v in zip(b,x)),Q(0))
    return A,b,ix,mul,av,bv,one

def quadratic():
    records=[];exact=0
    for p in range(5,21):
        for q in range(p//2,p-2):
            s,a,ec=spec(p,q)
            if s<2:continue
            A,b,ix,mul,av,bv,one=algebra(p,q,a);c=av(one)
            power=one
            for k in range(q):power=mul(power,c)
            d=vsub(vscale(av(power),Q(q+1)),mul(power,c))
            square=bv(mul(d,d))
            assert square,(p,q,'unexpected leading cancellation')
            records.append(dict(p=p,q=q,s=s,leading= str(-square),globalOrder=2*q+2))
            if p<=12:
                for h in (Q(1,16),Q(1,64)):
                    Y=[];K=[]
                    for i,(bi,o,k)in enumerate(ix):
                        Y.append(one[i]+h*sum((A[i][j]*K[j]for j in range(i)),Q(0)))
                        K.append(-sum((Y[o+j]*Y[o+k-j]for j in range(k+1)),Q(0)))
                    z=vsub(mul(vadd(one,vscale(c,h)),tuple(Y)),one)
                    nxt=1+h*bv(K);err=nxt-1/(1+h)
                    assert err==-h/(1+h)**2*bv(mul(z,z))
                    exact+=1
    print('quadratic leading square nonzero for all',len(records),'splits p=5..20; exact finite-step square identity',exact,'rational evaluations',flush=True)
    return records

def exp_coeff(p,q):
    s,a,ec=spec(p,q);assert s>=1 and q>s
    # Missing quadrature moment from monic annihilator, integral t*P(t).
    B=Q(factorial(q)*factorial(s),factorial(q+s+1))
    var=Q((q+1)*(s+1),(p+1)**2*(p+2))
    lead=(-1)**s*B*var/(p+1)
    return lead

def exp_step_check(p,q,k):
    s,a,ec=spec(p,q);h=Q(1,2**k)
    P=AnalyticProgram(CASES[1]);A,b,ix,c=one_sparse(p,q,a)
    with G.context(precision=960):
        h0=G.mpfr(h);z=G.mpfr(0);y=(z,);A,b=cast((A,b),'raw',G.mpfr);c=tuple(map(G.mpfr,c));K=[];Y=[];T=[]
        for i,row in enumerate(A):
            bi,o,j=ix[i]
            if not j:T.append(P.tape())
            v=h0*lin(row,K,1,z)[0]if row else z
            Y.append(v);K.append(T[bi].push((v,),h0*c[i]))
        out=h0*lin(b,K,1,z)[0];truth=-G.log1p(-h0)
        err=out-truth;lead=G.mpfr(exp_coeff(p,q))*h0**(p+2)
        return float(abs((err-lead)/lead))
def exp_checks():
    rows=[]
    for p in (6,8,12,16):
        q=p//2
        for k in (8,16,32):
            e=exp_step_check(p,q,k);rows.append(dict(p=p,q=q,k=k,relativeNextCoefficient=e))
        print('exp',p,'q',q,'next coefficient relative error at h=2^-32',rows[-1]['relativeNextCoefficient'],flush=True)
    return rows
def main():
    a=quadratic();b=exp_checks()
    finer=[run(CASES[1],6,3,N)for N in (64,128,256,512,1024)]
    print('exponential p6 coarse apparent high order returns toward p+1: finest ratio',finer[-2]['log2Error']-finer[-1]['log2Error'])
    gzwrite(HERE/'special-flows.json.gz',dict(quadratic=a,exponential=b,exponentialFiner=finer))
if __name__=='__main__':main()
