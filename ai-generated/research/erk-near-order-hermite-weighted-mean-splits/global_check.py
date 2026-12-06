#!/usr/bin/env python3
"""Exact-flow global coefficient and superconvergence checks for split methods."""
from factorization import *
from statistics import median

CASES=(
 dict(id='quadratic-decay',variables=['y'],aux=[],equations=['-y*y'],y0=(Q(1),),T=Q(1,2)),
 dict(id='exponential-rhs',variables=['y'],aux=[],equations=['exp(y)'],y0=(Q(0),),T=Q(1,4)),
 dict(id='noncommuting-linear-time',variables=['x','y'],aux=[],equations=['-x+(1+3*t)*y','2*y'],y0=(Q(1),Q(1,2)),T=Q(1,2)))
ORDERS=(6,8,12);NGRID=(8,16,32,64)
def sgn(k):return -1 if k%2 else 1
def exact_y(c,t):
    if c['id']=='quadratic-decay':return (1/(1+t),)
    if c['id']=='exponential-rhs':return (-G.log(1-t),)
    return (G.exp(-t)+t*G.exp(2*t)/2,G.exp(2*t)/2)
def F(c,t):
    if c['id']=='quadratic-decay':return ((1/(1+t)**2,),)
    if c['id']=='exponential-rhs':return ((1/(1-t),),)
    return ((G.exp(-t),t*G.exp(2*t)),(0,G.exp(2*t)))
def psi_der(c,t,j):
    if c['id']=='quadratic-decay':
        return ((Q(2,factorial(2-j))*(1+t)**(2-j)if j<=2 else Q(0),),)
    if c['id']=='exponential-rhs':
        return (((1-t)if j==0 else -Q(1)if j==1 else Q(0),),)
    et=G.exp(t)
    return ((et,-(t+j)*et),(0,(-2)**j*G.exp(-2*t)))
def y_der(c,t,k):
    if c['id']=='quadratic-decay':return (sgn(k)*factorial(k)/(1+t)**(k+1),)
    if c['id']=='exponential-rhs':return (Q(factorial(k-1))/(1-t)**k,)
    return (sgn(k)*G.exp(-t)+G.exp(2*t)/2*(2**k*t+k*2**(k-1)),G.exp(2*t)*2**k/2)
def global_coeff(c,p,q):
    # Taylor is the additional symbolic split q=p,s=-1.
    s=p-q-1;n=p+1;j=s+1;k=q+1;T=c['T'];case=c['id']
    if case=='quadratic-decay':
        I=((1+T)**(1-p)-1)/(1-p)
        v=(Q(factorial(2),factorial(2-j))*sgn(k)*factorial(k)*I if j<=2 else Q(0),)
    elif case=='exponential-rhs':
        I=((1-T)**(1-p)-1)/(p-1)
        v=(sgn(j)*factorial(k-1)*I if j<=1 else Q(0),)
    else:
        v=(sgn(k)*T+Q(2**k,4)*(k-2*j)*(G.exp(3*T)-1)/3,
           sgn(j)*2**(j+k-1)*T)
    return vscale(mvm(F(c,T),v),Q(sgn(s),factorial(n)))

def boundary(c,p,q):
    s=p-q-1;n=p+1;T=c['T']
    v=vsub(mvm(psi_der(c,T,s),y_der(c,T,q+1)),
           mvm(psi_der(c,Q(0),s),y_der(c,Q(0),q+1)))
    return vscale(mvm(F(c,T),v),Q(sgn(s),factorial(n)))

def boundary_checks():
    n=0
    with G.context(precision=640):
        for c in CASES:
            for p in range(2,21):
                for q in range(max(1,p//2),p):
                    a=global_coeff(c,p,q);b=global_coeff(c,p,q+1);v=boundary(c,p,q)
                    z=vsub(vsub(a,b),v)
                    if c['id']!='noncommuting-linear-time':assert not any(z),(c['id'],p,q)
                    else:assert norm(z)<G.mpfr(2)**-550*(1+norm(a)+norm(b)),(p,q,z)
                    n+=1
    print('all',n,'adjacent global coefficient boundary identities checked; scalar cases rational, noncommuting case high-precision exact flow',flush=True)

def step(P,t,y,h,tab):
    p=len(tab[0]);A,b,ix,c=tab;z=G.mpfr(0);zero=(z,)*P.d;K=[];T=[]
    for i,row in enumerate(A):
        bi,off,k=ix[i]
        if not k:T.append(P.tape())
        V=y if not k else zero
        if row:V=tuple(x+h*a for x,a in zip(V,lin(row,K,P.d,z)))
        val=T[bi].push(V,(t if not k else z)+h*c[i]);K.append(val)
    return tuple(x+h*a for x,a in zip(y,lin(b,K,P.d,z)))

def run(c,p,q,N):
    with G.context(precision=512):
        P=AnalyticProgram(c);h=G.mpfr(c['T']/N);y=tuple(map(G.mpfr,c['y0']))
        if q<p:
            s,a,ec=spec(p,q);A,b,ix,cc=one_sparse(p,q,a);A,b=cast((A,b),'raw',G.mpfr);tab=A,b,ix,tuple(map(G.mpfr,cc))
        for j in range(N):
            t=j*h
            if q==p:
                T=P.tape();z=G.mpfr(0);v=y;w=y
                for k in range(p):
                    f=T.push(v,t if k==0 else h if k==1 else z)
                    v=tuple(h*x/(k+1)for x in f);w=vadd(w,v)
                y=w
            else:y=step(P,t,y,h,tab)
            stepcheck(y)
        yy=tuple(map(Q,y))
    with G.context(precision=640):
        t=G.mpfr(c['T']);truth=tuple(map(Q,exact_y(c,t)));e=dif(yy,truth)
        h=c['T']/N;scaled=tuple(x/h**p for x in e);lead=global_coeff(c,p,q)
        err=norm(e);scalednorm=norm(scaled);leading=norm(lead)
        floor=(1+norm(truth))*G.mpfr(2)**-470
        return dict(id=c['id'],p=p,q=q,s=p-q-1,N=N,log2Error=lg(err),resolved=bool(err>floor),
                    predictedZero=not any(lead),log2ScaledError=lg(scalednorm),log2Predicted=lg(leading),
                    relativeScaledDiscrepancy=float(norm(dif(scaled,lead))/leading)if leading else None)
def main():
    boundary_checks()
    rows=[]
    for c in CASES:
        for p in ORDERS:
            for q in range(p//2,p+1):
                R=[run(c,p,q,N)for N in NGRID];rows.extend(R)
                r=R[-1];rate=R[-2]['log2Error']-r['log2Error']if all(x['resolved']for x in R[-2:]) else None
                print(c['id'],p,q,'leadingZero',r['predictedZero'],'observed order',rate,'scaled difference',r['relativeScaledDiscrepancy'],flush=True)
    gzwrite(HERE/'global-cells.json.gz',rows)
    # Nonzero coefficients: first-order asymptotic relative discrepancy.
    x=[r['relativeScaledDiscrepancy']for r in rows if r['N']==NGRID[-1]and not r['predictedZero']]
    zz=[r for r in rows if r['N']==NGRID[-1]and r['predictedZero']]
    print('finest nonzero prediction median/max',median(x),max(x),'n',len(x))
    print('zero leading finest cells',len(zz),'resolved',sum(r['resolved']for r in zz))
if __name__=='__main__':main()
