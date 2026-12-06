"""Final scalar cardinal identities certifying four recipient clocks."""
from itertools import combinations
from flint import nmod_poly
from sympy import isprime
p=10000019
fixed=[6975565,5512784,5000010,4487236,3024455,1]
root15=4417259
iv=lambda y:pow(int(y)%p,-1,p)
q=lambda x,y:int(x)*iv(y)%p
x=nmod_poly([0,1],p)
def main():
    assert isprime(p) and root15**2%p==15 and len(set([0,*fixed]))==7
    D=lambda t:132*t**5-330*t**4+300*t**3-120*t**2+20*t-1
    assert all(D(t)%p==0 for t in fixed[:-1])
    n=m=0
    for t in fixed[:-1]:
        G=[q(t*(1+j*root15*iv(5)),2) for j in (-1,0,1)];om=[5,8,5]
        assert len(set([0,*G,*fixed]))==10
        P=x*(x-t)
        for g in G:P*=x-g
        for Y in fixed:
            assert (int(P.integral()(Y))==0)==(Y==t);n+=1
        for R in fixed:
            if R==t:continue
            for Y in fixed:
                if Y in (R,t):continue
                rho=[]
                for g in G:
                    f=P*(x-R)//(x-g)
                    rho.append(q(f.integral()(Y),f(g)))
                for a,b in combinations(range(3),2):
                    assert (rho[a]*om[b]-rho[b]*om[a])%p;m+=1
    assert (n,m)==(30,300)
    print('All 30 first distinct fixed-label integrals agree with the strict Gaussian-only zero.')
    print('All 300 two-support true fixed-row / donor cross-products are nonzero, with unit cardinal denominators.')
if __name__=='__main__':main()
