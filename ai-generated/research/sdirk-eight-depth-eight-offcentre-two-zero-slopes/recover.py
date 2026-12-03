"""Optional discovery replay of the archived monic short divisors by modular CRT."""
from math import gcd,isqrt
from fractions import Fraction
from flint import nmod_poly as N,fmpz
from certify import phase,rank,coordinates
from field import Field

class Mod(Field):
    def __init__(self,coeff,p):
        f=N(coeff,p)
        if f.degree()!=len(coeff)-1:raise ValueError
        self.p=p;self.mod=f*pow(int(f.leading_coefficient()),-1,p)
    def inv(self,f):
        d,s,_=f.xgcd(self.mod)
        if d.degree()!=0:raise ValueError
        return s*pow(int(d[0]),-1,self.p)
    def from_table(self,m):
        t={tuple(j):z for j,z in m};ny=max(j for i,j,k in t);ng=max(i for i,j,k in t)
        return self.trim([N([t.get((i,j,0),0) for i in range(ng+1)],self.p)%self.mod for j in range(ny+1)])

def recover(a,m):
    stop=isqrt(m//2);x,y,r,s=m,a,0,1
    while y>stop:
        k,t=divmod(x,y);x,y,r,s=y,t,s,r-k*s
    if not s or abs(s)>stop or gcd(y,s)!=1:return
    w=Fraction(y,s)
    return [w.numerator,w.denominator]

def run(d):
    n=2 if d==54 else 1;target=coordinates[str(d)]
    a=[0]*(n*d);m=1;nextp=2**30;good=0
    for _ in range(2000):
        nextp+=2
        if nextp%2==0:nextp+=1
        while not fmpz(nextp).is_prime():nextp+=2
        p=nextp
        try:
            A=Mod(phase['covers'][str(d)],p)
            h=A.gcd(*reversed([A.from_table(t)for t,c,u in rank['projections']]))
            if len(h)!=n+1:continue
        except (ValueError,ZeroDivisionError):continue
        z=[int(t[i])for t in h[:-1] for i in range(d)]
        if good and good%32==0:
            rec=[recover(v,m)for v in a]
            if rec==target and all(b%p and u*pow(b,-1,p)%p==t for (u,b),t in zip(rec,z)):
                print('degree',d,'recovered full archived short coordinates after',good,'CRT primes and a new checking prime; original divisions are checked by certify.py.')
                return
        mult=pow(m%p,-1,p);a=[c+m*((v-c)*mult%p)for c,v in zip(a,z)];m*=p;good+=1
    raise ValueError('insufficient CRT primes')

if __name__=='__main__':
    run(54);run(72)
