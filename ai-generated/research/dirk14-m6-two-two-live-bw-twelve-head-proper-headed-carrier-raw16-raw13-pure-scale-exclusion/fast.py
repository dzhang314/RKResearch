"""FLINT factor-level finite-field check, including all conjugate pairs."""
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly, fq_default_poly_ctx
from common import D,P,FACTORS,f25,profile,report

class Place:
    def __init__(self,M,R,p=0):
        self.M=M
        self.R=R
        self.a=(p if isinstance(p,fq_default_poly) else R([p]))%M
    def e(self,b):
        if isinstance(b,Place):
            assert b.M==self.M
            return b
        return Place(self.M,self.R,b)
    def __bool__(self):
        return not self.a.is_zero()
    def __neg__(self):
        return Place(self.M,self.R,-self.a)
    def __add__(self,b):
        return Place(self.M,self.R,self.a+self.e(b).a)
    __radd__=__add__
    def __sub__(self,b):
        return self+-b
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        return Place(self.M,self.R,self.a*self.e(b).a)
    __rmul__=__mul__
    def __truediv__(self,b):
        b=self.e(b)
        d,s,_=b.a.xgcd(self.M)
        assert d.is_one()
        return Place(self.M,self.R,self.a*s)
    def __rtruediv__(self,b):
        return self.e(b)/self
    def __pow__(self,n):
        return Place(self.M,self.R,pow(self.a,n,self.M)) if n else self.e(1)

def trim(a):
    a=list(a)
    while a and not a[-1]:
        a.pop()
    return a

def remainder(a,b):
    a=list(a)
    while len(a)>=len(b):
        j=len(a)-len(b)
        c=a[-1]/b[-1]
        for i,v in enumerate(b):
            a[i+j]-=c*v
        a=trim(a)
    return a

def relative_gcd(a,b):
    while b:
        a,b=b,remainder(a,b)
    return a

def eval_poly(p,t):
    z=0
    for k in reversed(p):
        z=z*t+k
    return z

def main():
    R=fmpz_mod_poly_ctx(P)
    f=R(f25())
    assert f.degree()==25
    ls=f.factor()[1]
    assert [tuple(int(v) for v in p.coeffs()) for p,m in ls]==list(FACTORS)
    assert all(m==1 for _,m in ls)
    places=[]
    for M,_ in ls:
        K=fq_default_ctx(modulus=M,var='u')
        z,b=profile(K.gen())
        assert all(not v.is_zero() for v in (*z,*b))
        assert all(not (v-w).is_zero() for i,v in enumerate(z) for w in z[:i])
        A=fq_default_poly_ctx(K)
        Da=A(list(D))
        assert Da.degree()==6
        fs=Da.factor()[1]
        assert all(n==1 for _,n in fs)
        places.append(sorted(g.degree() for g,_ in fs))
        for g,_ in fs:
            a=Place(g,A,A.gen())
            xx=[a.e(k) for k in z]
            bb=[a.e(k) for k in b]
            f=[[(sum(D[i]*a**(i-1-j) for i in range(j+1,7)))*x**j/v
                for j in range(6)] for x,v in zip(xx,bb)]
            def col(i,j,k):
                return trim((xx[j]-xx[i])*c-(xx[k]-xx[i])*d+(xx[k]-xx[j])*e
                            for c,d,e in zip(f[k],f[j],f[i]))
            h,k=col(0,1,2),col(0,1,3)
            assert max(len(h),len(k))==6 and len(relative_gcd(h,k))==1
            for j in (0,2,3):
                ids=[i for i in range(4) if i!=j]
                assert eval_poly(col(*ids),a/xx[j])
    assert places==[[1]*6,[1,1,2,2]]
    report()

if __name__=="__main__":
    main()
