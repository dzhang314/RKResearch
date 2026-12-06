"""A compatible number-field place for the two fixed rows and the cubic marker."""
from itertools import permutations
from flint import nmod_poly
from sympy import isprime

p=10000019
fixed=[6975565,5512784,5000010,4487236,3024455]
root15=4417259
iv=lambda x:pow(int(x)%p,-1,p)
q=lambda x,y:int(x)*iv(y)%p
x=nmod_poly([0,1],p)
F=lambda a:a*(132*a**5-330*a**4+300*a**3-120*a**2+20*a-1)%p
J=lambda a:a**3*(3*a*a-15*a+20)*iv(48)%p

def main():
    assert isprime(p) and root15**2%p==15
    assert len(set([0,*fixed,1]))==7 and all(F(t)==0 for t in fixed)
    first=tests=0
    for t in fixed:
        G=[t*(1+j*root15*iv(5))*iv(2)%p for j in (-1,0,1)]
        for s,e in [(q(g,2),g) for g in G]+[(g,2*g%p) for g in (G[0],G[2])]:
            K=e if s in G else s
            nodes=[*G,K]
            assert len(set([0,*nodes,*fixed,1]))==11 and all(F(a) for a in nodes)
            om=dict(zip(nodes,[5,8,5,0]))
            N=x
            for a in nodes:N*=x-a
            for Y in [*fixed,1]:
                assert (int(N.integral()(Y))==0)==(Y==t)
                first+=1
                if Y==t:continue
                rr={}
                for a in nodes:
                    poly=N*(x-t)//(x-a)
                    rr[a]=q(poly.integral()(Y),poly(a))
                for H,B,A in permutations([a for a in nodes if a!=e]):
                    h=q(H,s); b=q(B,s)
                    den=(3*F(e)+(b-2)*q(q(F(H),J(h))-3*F(e),h-2))%p
                    psi={e:iv(3),H:J(h),B:q(F(B),den)}
                    assert sum((rr[A]*om[a]-om[A]*rr[a])*w for a,w in psi.items())%p
                    tests+=1
    assert (first,tests)==(150,750)
    print('All 150 first-fixed scalar checks allow just the donor abscissa in each configuration.')
    print('All 750 marker/second-fixed row determinants have unit denominators and nonzero residue.')

if __name__=='__main__':main()
