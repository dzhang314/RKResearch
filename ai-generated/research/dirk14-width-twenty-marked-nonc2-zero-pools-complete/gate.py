from flint import nmod_poly, fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
from math import comb
from os import environ,pathsep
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

for p in (1009,1013,1019):
    assert den%p and num[-1]%p and 3432%p
    Q=nmod_poly([x*pow(den,-1,p)%p for x in num],p)
    assert Q.degree()==120 and Q.gcd(Q.derivative()).degree()==0
    _,ff=Q.factor()
    ff=sorted(ff,key=lambda item:(item[0].degree(),tuple(int(x) for x in item[0])))
    product=nmod_poly([int(Q[120])],p)
    bez=[]
    for f,m in ff:
        assert m==1
        product*=f
        fq=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in f]),fq_type="FQ_NMOD")
        R=fq_default_poly_ctx(fq)
        u=fq.gen()
        L=R(LE); K=R(KE)
        a,b=L(u),K(u)
        assert a and b and b-49*a and u-1
        P,r=divmod(K*a-L*b,R([-u,1]))
        assert not r and P.degree()==6 and P[6]==-3432*b
        P=P.monic()
        J=R([0]+[P[j]*pow(j+1,-1,p) for j in range(7)])
        if mode=="fast":
            C,v,w=P.xgcd(J)
        else:
            A,B=P,J
            x,y,t,z=R([1]),R([0]),R([0]),R([1])
            while B:
                q,r=divmod(A,B)
                A,B=B,r
                x,y=y,x-q*y
                t,z=z,t-q*z
            norm=A.leading_coefficient().inverse()
            C,v,w=A*norm,x*norm,t*norm
        assert C==R([1]) and v*P+w*J==C
        v,w=v%J,w%P
        bez.append([[list(map(int,t.to_list())) for t in a] for a in (v,w)])
    assert product==Q
    print(p,"complete factor degrees",[f.degree() for f,_ in ff],"primitive Bézout",sha256(repr(bez).encode()).hexdigest())
print("Both grade-seven alternatives covered for the marked f6=6 non-C(2) zero-pool case.")
