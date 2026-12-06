"""Simple roots and distinct fixed-recipient critical parameters for every donor quartet."""
from itertools import combinations
from math import prod
from sympy import isprime
p=10000019;fixed=[0,6975565,5512784,5000010,4487236,3024455,1]
D=lambda t:132*t**5-330*t**4+300*t**3-120*t*t+20*t-1
def main():
    assert isprime(p) and len(set(fixed))==7 and all(D(t)%p==0 for t in fixed[1:-1])
    n=m=0
    for donors in combinations(fixed[1:],4):
        ts=(0,*donors);ys=[]
        for a in fixed:
            k=prod(a-t for t in ts)%p
            d=sum(prod(a-t for t in ts if t!=v) for v in ts)%p
            ys.append((a+k*pow(d,-1,p))%p);n+=1
        for u,v in combinations(ys,2):assert u!=v;m+=1
    assert (n,m)==(105,315)
    print('All 105 fixed critical denominators are units and all 315 within-quartet pairs are separated.')
if __name__=='__main__':main()
