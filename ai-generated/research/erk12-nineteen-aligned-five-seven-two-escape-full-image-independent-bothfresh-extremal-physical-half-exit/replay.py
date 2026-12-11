import sys,runpy,math,flint
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
base=Path(__file__).resolve().parent.parent
prefix="erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-"
sys.path.insert(0,str(base/(prefix+"zero-pool-both-repeat-no-cross-exit")))
with redirect_stdout(StringIO()):
    data=runpy.run_path(str(base/(prefix+"bothfresh-extremal-equal-half-exit")/"replay.py"))
L,F,G,A,B=(data[k]for k in ("L","F","G","A","B"))
CC=flint.fmpz_mpoly_ctx.get(['t','a','b']);T,Aa,Bb=CC.gens()
def prim(Q):return Q//math.gcd(*map(int,Q.to_dict().values()))
def sub(Q):return prim(sum(int(v)*T**i*(1-T)**j*Aa**k*Bb**l for(i,j,k,l),v in Q.to_dict().items()))
FF=list(map(sub,(L,F,G,A,B)))
assert [q.degrees()for q in FF]==[(8,3,3),(7,3,3),(7,3,3),(10,10,0),(10,0,10)]
W=[prim(FF[i].resultant(FF[j],'b'))for i,j in [(0,1),(0,2),(1,2),(0,4),(1,4)]]
for i,Q in [(0,Aa**3*(T-1)**3),(2,Aa**3),(4,Aa**10)]:
    W[i],rr=divmod(W[i],Q);assert not rr
assert [w.degrees()for w in W]==[(30,15,0),(36,18,0),(33,15,0),(88,30,0),(78,20,0)]
def scale(Q,n,m):
    d={(int(i),int(k)):int(v)for(i,k,l),v in Q.to_dict().items()}
    w=max(n*i-m*k for i,k in d)
    coeff={k:v for(i,k),v in d.items()if n*i-m*k==w}
    return w,flint.fmpz_poly([coeff.get(i,0)for i in range(max(coeff)+1)])
x=flint.fmpz_poly([0,1])
w,h=scale(W[0],1,3); assert w==12 and h.degree()==3 and h[0]
w,h=scale(W[0],2,3); assert w==33 and h.degree()==9 and all(h[i]==0 for i in range(3)) and h[3]
w,h=scale(W[0],1,0);assert w==30 and h==h[15]*x**9*(x-4)**3*(x-5)**3 and h[15]
def shift(Q):return sum(int(v)*T**i*(Aa+5)**k for(i,k,l),v in Q.to_dict().items())
w,h=scale(shift(W[0]),1,1);assert w==27 and h==h[3]*x**3 and h[3]
assert [scale(W[1],n,m)[0]for n,m in [(1,3),(2,3),(1,0)]]==[12,36,36]
assert scale(shift(W[1]),1,1)[0]==30
assert 30*18+3*12+6*18+3*36+3*30==882
print('physical-half coincidence: exact root-growth caps prove t projection degree at most 882')
def prepare(p):
    MM=flint.nmod_mpoly_ctx.get(['t','a'],p)
    forms=[MM.from_dict({(k[0],k[1]):int(v)%p for k,v in W0.to_dict().items()})for W0 in W]
    p0=p-1;primes=[];j=2
    while j*j<=p0:
        if p0%j==0:
            primes.append(j)
            while p0%j==0:p0//=j
        j+=1
    if p0>1:primes.append(p0)
    root=next(g for g in range(2,p)if all(pow(g,(p-1)//j,p)!=1 for j in primes))
    def coeffs(P,el):
        m,n=P.degrees()[el],P.degrees()[1-el]
        data=[[0]*(n+1)for _ in range(m+1)]
        for key,v in P.to_dict().items():data[key[el]][key[1-el]]=int(v)
        return [flint.nmod_poly(arr,p)for arr in data]
    def inverse_ntt(a,g):
        n=len(a)
        j=0
        for i in range(1,n):
            bit=n>>1
            while j&bit:j^=bit;bit>>=1
            j^=bit
            if i<j:a[i],a[j]=a[j],a[i]
        k=2
        while k<=n:
            w=pow(g,n//k,p)
            for i in range(0,n,k):
                r=1
                for j in range(i,i+k//2):
                    x,y=a[j],a[j+k//2]*r%p
                    a[j]=(x+y)%p;a[j+k//2]=(x-y)%p
                    r=r*w%p
            k*=2
        d=pow(n,-1,p);return [x*d%p for x in a]
    def r(i,j,el):
        A,B=forms[i],forms[j]
        m,n=A.degrees()[el],B.degrees()[el]
        cap=m*B.degrees()[1-el]+n*A.degrees()[1-el]
        sz=1<<int(cap).bit_length()
        assert (p-1)%sz==0
        r=pow(root,(p-1)//sz,p)
        vc=1;vals=[]
        a,b=coeffs(A,el),coeffs(B,el)
        for j in range(sz):
            f=flint.nmod_poly([int(q(vc))for q in a],p)
            g=flint.nmod_poly([int(q(vc))for q in b],p)
            delta=m-f.degree();gamma=n-g.degree()
            if delta and gamma:s=0
            elif not f or not g:s=0
            else:
                s=int(f.resultant(g))
                if delta:s=s*pow(int(g[n]),delta,p)*(-1)**(n*delta)%p
                if gamma:s=s*pow(int(f[m]),gamma,p)%p
            vals.append(s);vc=vc*r%p
        a=inverse_ntt(list(vals),pow(r,-1,p))
        assert not any(a[cap+1:])
        out=flint.nmod_poly(a,p)
        node=1
        for expected in vals:
            assert int(out(node))==expected
            node=node*r%p
        return out
    return forms,r


p=12289
w,r=prepare(p)
assert [q.degrees()for q in w]==[(30,15),(36,18),(33,15),(88,30),(78,20)]
projs=[r(i,j,1)for i,j in [(0,1),(0,2),(1,2),(0,3),(1,4)]]
assert [q.degree()for q in projs]==[882,783,864,1890,1824]
h=projs[0]
for q in projs[1:]:h=h.gcd(q)
assert h.degree()==0
print('mod 12289: t degrees 882,783,864,1890,1824; first exact cap attained and common gcd one')
print('bothfresh extremal physical-half coincidence t+u=1 is impossible')
