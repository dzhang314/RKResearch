from flint import nmod_poly, fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
from math import comb,prod
from os import environ,pathsep
from itertools import combinations
from pathlib import Path
from hashlib import sha256
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
name="dirk14-width-twenty-marked-zero-pool-four-clean-exclusion"
digest="1a3665a6f2f4853981f78f5038d28bb94f4ffc2bf4cebc0cccc1b86b1b0b5f15"
roots=tuple(Path(z) for z in environ.get("RK_M5_INPUT_ROOTS",str(Path(__file__).resolve().parent.parent)).split(pathsep))
source=next(p/name for p in roots if (p/name/"SHA256SUMS").is_file() and
            sha256((p/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
den,ns=(source/"norm.exact.txt").read_text().splitlines()
den=int(den)
num=list(map(int,ns.split()))
LE=[(-1)**(7-i)*comb(7,i)*comb(7+i,i) for i in range(8)]
KE=[7,-336,3780,-16800,34650,-33264,12012]
assert len(num)==121

def f_poly(f,p):
    fq=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in f]),fq_type="FQ_NMOD")
    R=fq_default_poly_ctx(fq)
    u=fq.gen()
    L=R(LE); K=R(KE)
    a,bb=L(u),K(u)
    assert a and bb and bb-49*a and u-1
    B,rem=divmod(K*a-L*bb,R([-u,1]))
    assert not rem and B.degree()==6 and B[6]==-3432*bb
    B=B.monic()
    assert B.gcd(B.derivative()).degree()==0
    cs=[R([B[j] for j in range(i+1,7)]) for i in range(6)]
    def interval(k):
        return (1-u**(k+1))*pow(k+1,-1,p)-(1-u**(k+2))*pow(k+2,-1,p)
    hs=[sum((cs[i+1]*interval(i-j) for i in range(j,5)),R([0]))
        for j in range(5)]
    assert hs[-1]==R([interval(0)]) and hs[-1]
    one,zero=R([1]),R([0])
    def red(a):
        return a%B
    def inverse(a):
        d,x,y=a.xgcd(B)
        if d!=one:
            return None
        assert a*x+B*y==one
        return x%B
    def power(z,n):
        ans=one
        while n:
            if n%2:
                ans=red(ans*z)
            n//=2
            z=red(z*z)
        return ans
    if mode=="fast":
        assert len(cs)==6 and len(hs)==5
        t=[zero for _ in range(9)]
        m=[t[:i]+list(reversed(cs))+t[i+6:] for i in range(4)]+[t[:i]+list(reversed(hs))+t[i+5:] for i in range(5)]
        d=one
        for i in range(9):
            for j in range(i,9):
                if m[j][i] and (iv:=inverse(m[j][i])) is not None:
                    break
            else:
                raise AssertionError(("no unit pivot",i,f.degree()))
            if i!=j:
                m[i],m[j]=m[j],m[i]
                d=-d
            d=red(d*m[i][i])
            for j in range(i+1,9):
                a=red(m[j][i]*iv)
                if a:
                    for k in range(i+1,9):
                        m[j][k]=red(m[j][k]-a*m[i][k])
    else:
        def div_rem(A,Bb):
            A=A[:]
            n=len(Bb)-1
            iv=inverse(Bb[-1])
            assert iv is not None
            while len(A)-1>=n:
                k=len(A)-1-n
                a=red(A[-1]*iv)
                for j,v in enumerate(Bb):
                    A[k+j]=red(A[k+j]-a*v)
                while A and not A[-1]:
                    A.pop()
            return A
        def resultant(A,Bb):
            assert A and Bb
            m,n=len(A)-1,len(Bb)-1
            if n==0:
                return power(Bb[0],m)
            if m<n:
                ds=resultant(Bb,A)
                return -ds if m*n%2 else ds
            rem=div_rem(A,Bb)
            assert rem
            r=len(rem)-1
            ds=red(power(Bb[-1],m-r)*resultant(Bb,rem))
            return -ds if m*n%2 else ds
        d=resultant(cs,hs)
    di=inverse(d)
    assert di is not None and red(d*di)==one
    return [[int(a) for a in d[i].to_list()] for i in range(6)]

for p in (1009,1013,1019):
    assert den%p and num[-1]%p and 3432%p
    Q=nmod_poly([x*pow(den,-1,p)%p for x in num],p)
    assert Q.degree()==120 and Q.gcd(Q.derivative()).degree()==0
    _,ff=Q.factor()
    ff=sorted(ff,key=lambda item:(item[0].degree(),tuple(int(x) for x in item[0])))
    product=nmod_poly([int(Q[120])],p)
    check=[]
    for f,m in ff:
        assert m==1
        product*=f
        check.append(f_poly(f,p))
    assert product==Q
    out=sha256(repr(check).encode()).hexdigest()
    print(p,"complete factor degrees",[f.degree() for f,_ in ff],"resultant certificate",out)
p=40849
Kp=nmod_poly(KE,p); Lp=nmod_poly(LE,p)
roots=[u for u in range(p) if not Kp(u)]
assert len(roots)==6
def evaluate(poly,x):
    if mode=="fast": return int(poly(x))
    return sum(int(y)*pow(x,i,p) for i,y in enumerate(poly))%p
out=[]
for u in roots:
    T,r=divmod(Kp,nmod_poly([-u,1],p))
    assert not r
    H=nmod_poly([0]+[int(x)*pow(j,-1,p)%p for j,x in enumerate(T,1)],p)
    for a,b in combinations([x for x in roots if x!=u],2):
        out.append((evaluate(H,a)*evaluate(Lp,b)-evaluate(H,b)*evaluate(Lp,a))%p)
assert len(out)==60 and all(out) and prod(out)%p==18627
print("Fixed K6 ratios on 60 ordered latest/earlier-pair placements: product 18627 modulo 40849.")
print("Every three-clean extra-seventh candidate fails the paid grade-four contrast cut.")
