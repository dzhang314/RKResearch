"""Exact reusable guarded arithmetic-hole-six diagonal; no huge ambient powers."""
from check_regular_finite import project,mod2,cj,divide
from regular_model import model,C,g,red,Q
from exact_split_crt_fast import lift_crt
from flint import nmod_mpoly_ctx,nmod_poly,fmpz
from functools import lru_cache
from time import monotonic
from hashlib import sha256
import gzip,json,os,sys

def maxdivide(A,B):
    k=0
    co=cj(B);N=red(B*co)
    while True:
        P,E=divmod(red(A*co),N)
        if E:return A,k
        assert red(B*P)==A
        A=P;k+=1

def modq(a,p):
    a=Q(a)
    return int(a.p)*pow(int(a.q),-1,p)%p

def asg(U,p):
    a=U.to_dict()
    assert U.degrees()[0]==0 and U.degrees()[2:]==(0,0)
    return nmod_poly([int(a.get((0,j,0,0),0)) for j in range(U.degrees()[1]+1)],p)

def coords(U):
    d=U.to_dict();cap=U.degrees()[2]
    def rep(a):
        a=Q(a);return (hex(int(a.p)),hex(int(a.q)))
    return [[rep(d.get((i,0,k,0,0),0)) for k in range(cap+1)] for i in (0,1)]

@lru_cache(None)
def exact_head():
    a,b=project()[0]
    H,scale,cap=lift_crt(a,b)
    assert cap==4613 and H.degrees()==(1,0,4396,0,0)
    gs=model()[2];nb=gs[3]
    e0=min(k for (_,_,k,_,_) in H.to_dict())
    R,e1=maxdivide(divide(H,g**e0),nb)
    assert (e0,e1)==(171,126) and R.degrees()==(1,0,3721,0,0)
    # Each division checked by multiplication in the quadratic field.
    # Avoid constructing the large unreduced ambient power nb^126.
    p=1009
    assert fmpz(p).is_prime()
    t0=285
    assert (2*t0*t0-1)%p==0 and 4*t0%p!=0
    M=nmod_mpoly_ctx.get(("r","gamma","s","y"),p,ordering="lex")
    mod=lambda a:mod2(a,p,t0,M)
    A,B=map(mod,(a,b))
    assert A.degrees()==(30,59,0,0) and B.degrees()==(37,81,0,0)
    hm=asg(mod(H),p)
    rm=asg(mod(R),p)
    scale0=modq(scale,p)
    assert scale0 and hm.degree()==4396 and rm.degree()==3721
    assert hm==scale0*asg(A.resultant(B,0),p)
    assert hm==rm*nmod_poly([0,1],p)**171*asg(mod(nb),p)**126
    print("exact raw gamma degree 4396; p1009 full degree 4396, entire polynomial matches",flush=True)
    print("exact true gamma^171 n_beta^126 removed; residual gamma degree 3721; p1009 full degree 3721 (with multiplicities)",
          flush=True)
    src=json.dumps(coords(R),separators=(',',':')).encode('ascii')
    digest=sha256(src).hexdigest()
    print("guarded exact coefficient fingerprint",digest,flush=True)
    return (H,R,scale,digest)

def check_locator(R):
    a,b=project()[0]
    gs=model()[2];na,Lr=gs[2],gs[5]
    N=red(na.resultant(Lr,1))
    assert N.degrees()==(1,0,12,0,0)
    A=red(a.resultant(Lr,1))
    assert A.degrees()==(1,0,236,0,0)
    assert divide(A,N).degrees()==(1,0,224,0,0)
    U,k=maxdivide(R,N)
    assert k==2 and U.degrees()==(1,0,3697,0,0)
    p=1009;V=nmod_mpoly_ctx.get(("r","gamma","s","y"),p)
    mod=lambda a:asg(mod2(a,p,285,V),p)
    r,n,u=map(mod,(R,N,U))
    assert [z.degree() for z in (r,n,u)]==[3721,12,3697]
    assert r==n*n*u and u.gcd(n)==1
    print("exact degree-12 Gauss locator divides Res_r(S0,L4) and occurs exactly squared;",
          "degree3697 complement has full coprime reduction",flush=True)
    return N,U

if __name__=="__main__":
    H,R,k,d=exact_head()
    N,U=check_locator(R)
    if len(sys.argv)>1:
        name=sys.argv[1]
        payload={'primitive':coords(R),'fingerprint':d}
        with gzip.open(name+'.tmp','wt',compresslevel=1) as f:
            json.dump(payload,f,separators=(',',':'))
        os.replace(name+'.tmp',name)
        print("reusable optional scratch checkpoint recorded",flush=True)
