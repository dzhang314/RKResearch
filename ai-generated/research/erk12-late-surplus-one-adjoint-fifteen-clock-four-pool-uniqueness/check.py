"""Quartic moment constraints over a common split place, including unequal fixed-node counts."""
from itertools import combinations,product
from flint import nmod_mat,nmod_poly
from sympy import isprime
p=10000019;R=[6975565,5512784,5000010,4487236,3024455];L=[0,*R,1]
iv=lambda a:pow(int(a)%p,-1,p)
q=lambda a,b:int(a)*iv(b)%p
x=nmod_poly([0,1],p)
def mom(P,t,n):return [int((x**j*P).integral()(t)) for j in range(n)]
def minor(P,t):
    m=mom(P,t,3);return (m[0]*m[2]-m[1]**2)%p
def quad(P,t):
    m=mom(P,t,4);d=m[0]*m[2]-m[1]**2
    a=q(m[1]*m[2]-m[0]*m[3],d);b=q(m[1]*m[3]-m[2]**2,d)
    return x*x+a*x+b,(a*a-4*b)%p
def main():
    assert isprime(p) and len(set(L))==7 and all((132*t**5-330*t**4+300*t**3-120*t*t+20*t-1)%p==0 for t in R)
    three=two=separate=mixed=ones=0
    for v in R:
        H=[*L,(1-q(v,2))%p];assert len(set(H))==8;ds={}
        for t in R:
            for a,b,c in combinations(H,3):
                assert minor((x-a)*(x-b)*(x-c),t);three+=1
            ds[t]=[]
            for a,b in combinations(H,2):
                Q,disc=quad((x-a)*(x-b),t)
                assert disc and all(Q(j) for j in H);two+=1;ds[t].append(Q)
        for t,u in combinations(R,2):
            for Q,S in product(ds[t],ds[u]):assert Q.gcd(S).degree()==0;separate+=1
    for t in R:
        for a,b in combinations(L,2):
            Q,_=quad((x-a)*(x-b),t)
            for u in R:
                if u==t:continue
                for c in L:assert minor((x-c)*Q,u);mixed+=1
    for t,u in combinations(R,2):
        for a,b in product(L,repeat=2):
            m,n=mom(x-a,t,5),mom(x-b,u,5)
            assert nmod_mat([m[:4],m[1:],n[:4],n[1:]],p).det();ones+=1
    assert (three,two,separate,mixed,ones)==(1400,700,39200,2940,490)
    print('1400 three-prescribed moment obstructions; 700 nondegenerate two-prescribed quadratics, all 39200 cross-donor pairs coprime.')
    print('2940 two-fixed/one-fixed determinants and 490 one-fixed/one-fixed moment matrices are nonsingular.')
if __name__=='__main__':main()
