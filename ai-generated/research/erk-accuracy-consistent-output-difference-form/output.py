"""Exact consistency of the anchored output representation, and binary replay."""
from scalar_profile import Q
import gmpy2 as g

def effective(b):
    """Stored mathematical weights when the first coefficient is implicit."""
    b=tuple(map(Q,b));return (1-sum(b[1:]),*b[1:])

def exact_increment(K,b,h):
    """Exact rational increment at fixed slopes; caller supplies effective b."""
    h=Q(h);b=tuple(map(Q,b));K=[tuple(map(Q,k))for k in K]
    return tuple(h*sum(b[i]*K[i][j]for i in range(len(K)))for j in range(len(K[0])))

def direct(K,b,h,q):
    """Independent multiply and add, natural stage order, then multiply by h."""
    with g.context(precision=q):
        F=g.mpfr;z=[F(0)]*len(K[0]);h=F(h)
        for i,a in enumerate(b[:len(K)]):
            if not a:continue
            a=F(a)
            for j,k in enumerate(K[i]):z[j]=z[j]+a*k
        return tuple(h*k for k in z)

def centered(K,b,h,q):
    """Sum weighted differences first; add anchor once; final h product."""
    with g.context(precision=q):
        F=g.mpfr;z=[F(0)]*len(K[0]);h=F(h)
        for i,a in enumerate(b[1:len(K)],1):
            if not a:continue
            a=F(a)
            for j,k in enumerate(K[i]):z[j]=z[j]+a*(k-K[0][j])
        pre=tuple(z)
        return tuple(h*(v+k)for v,k in zip(K[0],z)),pre

def rn(x,q):
    with g.context(precision=q):return Q(g.mpfr(Q(x)))
def gamma(k,u):
    assert k*u<1
    return k*u/(1-k*u)

def fixed_slopes(m,K,b,h,q,delta,pre=None):
    # Exact rational ideal output, and exact correctly-rounded ideal.
    # This isolates output formation from the already-computed stage slopes.
    H=Q(h);assert H>0
    # The preregistered empirical step sizes are powers of two;
    # multiplication by H is exact in the broad-exponent binary model.
    hn,hd=int(H.numerator),int(H.denominator)
    assert hn&(hn-1)==0 and hd&(hd-1)==0
    K=[tuple(map(Q,k))for k in K];b=tuple(map(Q,b));u=Q(2)**(-q)
    bc=b if pre is None else effective(b)
    n=len(K[0]);s=len(K)
    assert all(x==0 for x in bc[s:])
    ideal=tuple(H*sum(bc[i]*K[i][j]for i in range(s))for j in range(n))
    correct=tuple(rn(v,q)for v in ideal);data={'ideal':ideal,'correct':correct,
        'correctComponents':sum(Q(v)==w for v,w in zip(delta,correct)),'components':n}
    if pre is None:
        r=sum(bool(v)for v in b[:s]);G=gamma(r,u)
        scale=tuple(sum(abs(b[i]*K[i][j])for i in range(s))for j in range(n))
        for j,v in enumerate(delta):assert abs(Q(v)-ideal[j])<=H*G*scale[j]
        data['sumAbsoluteTerms']=tuple(H*v for v in scale)
    else:
        r=sum(bool(v)for v in b[1:s]);G=gamma(r+1,u);pre=tuple(map(Q,pre))
        scale=[];error=[];numdiff=exactdiff=sterbenz=0
        for j in range(n):
            a=Q(0);d=Q(0);localexact=True
            for i,v in enumerate(b[1:s],1):
                if not v:continue
                diff=K[i][j]-K[0][j];a+=abs(v*diff);d+=v*diff
                isexact=rn(diff,q)==diff
                k,l=K[i][j],K[0][j]
                # Both finite q-bit slopes, exact subtraction if within
                # factor two and same sign, including signed zero.
                st=k==0 or l==0 or (k*l>0 and abs(k)<=2*abs(l)and abs(l)<=2*abs(k))
                if st:assert isexact
                numdiff+=1;exactdiff+=isexact;sterbenz+=st
                localexact=localexact and isexact
            e=pre[j]-d
            assert abs(e)<=G*a
            if localexact:assert abs(e)<=gamma(r,u)*a
            assert Q(delta[j])==rn(H*(K[0][j]+pre[j]),q)
            scale.append(H*a);error.append(H*e)
        data.update(sumAbsoluteTerms=tuple(scale),preFinalCorrectionError=tuple(error),
          exactDifferences=exactdiff,sterbenzDifferences=sterbenz,differenceCount=numdiff)
    return data
