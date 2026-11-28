"""Full exact rank-loss exclusion, all protected finite residue components."""
from rank_model import model,projections,univar,lift,coeff
from flint import nmod_poly,fmpz,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from collections import Counter

class Ext:
    def __init__(self,K,W,f):
        self.K,self.W,self.f=K,W,f
    def __call__(self,x):
        if isinstance(x,Elt):assert x.B is self;return x
        return Elt(self,self.W(x))
    def gen(self):return Elt(self,self.W.gen())

class Elt:
    def __init__(self,B,P):self.B,self.P=B,P%B.f
    def __add__(self,x):return Elt(self.B,self.P+self.B(x).P)
    __radd__=__add__
    def __neg__(self):return Elt(self.B,-self.P)
    def __sub__(self,x):return self+-self.B(x)
    def __rsub__(self,x):return self.B(x)+-self
    def __mul__(self,x):return Elt(self.B,self.P*self.B(x).P)
    __rmul__=__mul__
    def __bool__(self):return bool(self.P)
    def __eq__(self,x):return self.P==self.B(x).P
    def __pow__(self,n):return Elt(self.B,pow(self.P,n,self.B.f))
    def inv(self):
        p,u,_=self.P.xgcd(self.B.f)
        assert p.degree()==0
        return Elt(self.B,u/p[0])
    def __repr__(self):return str(self.P)
def trim(a):
    while a and not a[-1]:a.pop()
    return a
def monic(A):
    if not A:return []
    ai=A[-1].inv()
    return [a*ai for a in A]
def rem(A,B):
    V=A[:]
    assert B and B[-1]==1
    while len(V)>=len(B):
        a=V[-1]
        d=len(V)-len(B)
        for i in range(len(B)):
            V[i+d]=V[i+d]-a*B[i]
        trim(V)
    return V
def gcd(A,B):
    while B:
        B=monic(B)
        A,B=B,rem(A,B)
    return monic(A)
def rmp(x,p):return int(x.p)*pow(int(x.q),-1,p)%p

def complete(P):
    unit,F=P.factor()
    assert unit==1
    Q=P**0
    for a,e in F:
        assert e==1 and a.leading_coefficient()==1
        Q*=a
    assert P==Q
    return F

def check():
    p=1013
    assert fmpz(p).is_prime()
    M,R,lc,rc,red,rows,gs,_=model()
    Vabs=univar(lift(M,1).resultant(R,1),0,4)
    assert Vabs.degree()==24 and Vabs.leading_coefficient()==1 and Vabs[0]
    assert [(f.degree(),i) for f,i in Vabs.factor()[1]]==[(24,1)]
    assert rmp(Vabs[0],p)!=0
    P=projections(red,rows)
    O=nmod_poly([rmp(x,p) for x in M.coeffs()],p)
    assert O.degree()==8 and O.leading_coefficient()==1 and O[0]!=0
    seen=Counter()
    for Z,e in complete(O):
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(
            [int(x) for x in Z.coeffs()]),var="g")
        W=fq_default_poly_ctx(K)
        gg=K.gen()
        gp=[gg**i for i in range(8)]
        def read_g(A):
            val=K(0)
            for (i,j,l,k),x in A.to_dict().items():
                assert i==l==k==0
                val+=rmp(x,p)*gp[j]
            return val
        # Guard units in the original v-parent before monic scaling.
        assert read_g(lc)!=0 and read_g(rc)!=0
        vv=W([read_g(coeff(R,0,i)) for i in range(4)])
        assert vv.degree()==3 and vv.leading_coefficient()==1 and vv[0]!=0
        for Z2,j in complete(vv):
            E=Ext(K,W,Z2)
            w=E.gen()
            wp=[w**i for i in range(3)]
            def read_r(A):
                acc=[E(0)]*(A.degrees()[2]+1)
                for (i,k,j,l),x in A.to_dict().items():
                    assert l==0
                    acc[j]+=wp[i]*E(rmp(x,p)*gp[k])
                return trim(acc)
            QQ=list(map(read_r,P))
            assert [len(Q)-1 for Q in QQ]==[6,9,2,3]
            assert gcd(QQ[0],QQ[1])==[E(1)]
            assert gcd(QQ[2],QQ[3])==[E(1)]  # alternate sixth multiplier loss
            seen[(Z.degree(),Z2.degree())]+=1
    assert seen==Counter({(2,1):3,(6,3):1})
    print("absolute degree 8 gamma and degree 24 v, both with nonzero constant")
    print("1013 complete fibers:",dict(seen),"; degrees 6,9,2,3 and both gcds one")
    print("all actual-sixth arithmetic-front early-rank-loss phases excluded")

if __name__=="__main__":
    check()
