from gates import *
from flint import fmpz,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter

def mod(q,p):
    return int(q.numerator)*pow(int(q.denominator),-1,p)%p
def reductions(A,K,W,ss):
    ta,ua,ga,sa=ss
    out=[K(0)]*(A.degrees()[3]+1)
    for (i,j,k,l,m),q in A.to_dict().items():
        out[l]+=mod(q,K.characteristic())*ta**i*ua**j*ga**k*sa**m
    return W(out)
def factors(f):
    z,v=f.factor();k=f**0*z
    for g,e in v:k*=g**e
    assert k==f
    return v
def root_places(maxp=2000):
    for p in range(1009,maxp):
        if not fmpz(p).is_prime():continue
        T=nmod_poly([-1,0,2],p)
        U=nmod_poly([2,-1,-4,1],p)
        t0=[(int(q),e) for q,e in T.roots()]
        u0=[(int(q),e) for q,e in U.roots()]
        if t0 and u0:
            yield p, t0[0][0],u0[0][0]
def check(p,t0,u0,expected=None):
    Rp,aa,bb=zero_pivot()
    H,J,K4,K5,DK=gates()[0]
    _,_,_,d1,d2=gates()[1]
    C0,X0,_,Delta,la,lb,a,b,x,c,k,ell,RI=gates()[2]
    D=gates()[3][2]
    GG=nmod_poly([mod(z,p) for z in Rp.coeffs()],p)
    if GG.degree()!=12:return None
    seen=Counter()
    for f,e in factors(GG):
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
        W=fq_default_poly_ctx(K);G=K.gen()
        b0=reductions(bb,K,W,(K(t0),K(u0),G,K(0)))[0]
        if b0==0:
            seen['lost d2',f.degree()]+=1
            continue
        s0=reductions(aa,K,W,(K(t0),K(u0),G,K(0)))[0]/b0
        dd=lambda A:reductions(A,K,W,(K(t0),K(u0),G,s0))
        R=[dd(A) for A in (H,J,K4,K5,DK)]
        if not any(A.degree()==B.degrees()[3] for A,B in zip(R,(H,J,K4,K5,DK))):
            seen['lost all pole leading', f.degree()]+=1
            continue
        gg=R[0]
        for v in R[1:]:gg=gg.gcd(v)
        seen['joint', f.degree(),gg.degree()]+=1
        if gg.degree()>0:
            gl=[]
            for n,A in [('C',C0),('X0',X0),('qLC',coeff(H,4,3)),('KLC',coeff(gates()[3][1],4,4)),
                      ('true d2',d2),('true D(s)',D),('La',la),('Lb',lb),('r-a',r-a),('r-b',r-b),
                      ('r-x',r-x),('r-c',r-c),('r-s',r-g*s),('r-y',r-g*gates()[3][-1])]:
                if not dd(A)%gg:gl.append(n)
            print('  residual pole gcd',str(f),gg,'lost',gl,flush=True)
    print(p,t0,u0,'degree12 factors',[(f.degree(),e) for f,e in factors(GG)],seen,flush=True)
    if expected is not None:assert seen==expected
    return seen
if __name__=='__main__':
    from time import monotonic
    start=monotonic()
    p,t0,u0=1031,752,316
    assert fmpz(p).is_prime() and (2*t0*t0-1)%p==0 and 4*t0%p!=0
    assert (u0**3-4*u0*u0-u0+2)%p==0 and (3*u0*u0-8*u0-1)%p!=0
    assert P([-1,0,2]).factor()[1]==[(P([-1,0,2]),1)]
    assert P([2,-1,-4,1]).factor()[1]==[(P([2,-1,-4,1]),1)]
    assert check(p,t0,u0,Counter({('joint',1,0):2,('joint',4,0):1,('joint',6,0):1}))
    print(f'True noncubic star fifth U=0 exclusion, complete (elapsed {monotonic()-start:.3f}s).')
