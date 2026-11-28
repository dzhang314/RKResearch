"""Exact isolated finite diagonal plus complete local rank, not nonexistence."""
from collections import Counter
from flint import fmpz
from exact_parent import *
from local_scalar import factors,reads
from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx

def pure_gamma(f):
    assert f.degrees()[:2]==(0,0) and f.degrees()[3:]==(0,0)
    return fmpq_poly([coeff(f,2,i).to_dict().get((0,0,0,0,0),0)
                       for i in range(f.degrees()[2]+1)])

def verify():
    start=monotonic()
    assert fmpz(p).is_prime()
    assert fmpq_poly([-1,0,2]).factor()[1]==[(fmpq_poly([-1,0,2]),1)]
    assert fmpq_poly([2,-1,-4,1]).factor()[1]==[(fmpq_poly([2,-1,-4,1]),1)]
    assert (2*t0*t0-1)%p==(u0**3-4*u0*u0-u0+2)%p==0
    assert (4*t0)%p and (3*u0*u0-8*u0-1)%p
    data=pair_fast()
    cuts,gs,mat,pc,fs=data
    S,Knot,H,d=mat
    C0,X0,V,Delta,la,lb,a,b,x,c,k=gs
    a3,dg,dh,*_=pc
    assert pure_gamma(dg).gcd(pure_gamma(dh))==1
    shapes=[]
    for j,f in enumerate(cuts):
        ar=f.degrees()[3]
        dg0=f.degrees()[2]
        assert ar==[4,6,8][j] and dg0==[37,50,62][j]
        assert all(gn+rn<=dg0 and xi==0 for _,_,gn,rn,xi in f.to_dict())
        shapes.append((ar,dg0))
    print('exact source bidegrees (pole,diagonal)',shapes,
          '; all weighted caps and true d1/d2 gcd checked',flush=True)
    P=[spec(z) for z in cuts]
    Rs=[]
    for i,j in combinations(range(3),2):
        m,A=shapes[i];n,B=shapes[j]
        R=uni(P[i].resultant(P[j],0))
        assert R.degree()==n*A+m*B-m*n
        Rs.append(R)
    assert [R.degree() for R in Rs]==[398,512,724]
    # Independently rebuild one exact diagonal, not just the certified support bound.
    R=exact()
    assert R.degrees()==(0,2,398)
    Gamma=Rs[0].gcd(Rs[1]).gcd(Rs[2])
    fs=factors(Gamma)
    assert Gamma.degree()==253 and len(fs)==24
    early=[('gamma',g),('early a',la),('early b',lb),('x-a',x-a),('x-b',x-b),
           ('c-a',c-a),('c-b',c-b),('d2',dh)]
    local=[('C',C0),('X0',X0),('a3',a3),('r-a',r-a),('r-b',r-b),('r-x',r-x),
           ('r-c',r-c),('r-c8',r-2*c+x),('S(r)',at(S,4,r)),('quartic leading',coeff(Knot,4,4))]
    ee=[(n,uni(spec(red(A)))) for n,A in early]
    ll=[(n,spec(red(A))) for n,A in local]
    seen=Counter()
    shapes_seen=Counter()
    for f,e in fs:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
        W=fq_default_poly_ctx(K);ga=K.gen()
        AA=[reads(A,K,W,ga) for A in P]
        if [A.degree() for A in AA]!=[4,6,8]:
            assert f.degree()==1 and not f[0] and [A.degree() for A in AA]==[3,6,8]
        GG=AA[0].gcd(AA[1]).gcd(AA[2])
        assert GG and GG.degree() in (1,2,3,4)
        z0=[n for n,B in ee if not B%f]
        shapes_seen[tuple(z0),f.degree(),e]+=1
        for q,v in factors(GG):
            zz=tuple(z0+[n for n,B in ll if not reads(B,K,W,ga)%q])
            assert zz
            # Every listed polynomial is an actual characteristic-zero source unit.
            # A value zero in this residue field is nevertheless allowed.
            seen[zz]+=1
            print('gamma residue factor (degree,mult)',(f.degree(),e),'r factor (degree,mult)',
                  (q.degree(),v),'; reduced source losses',', '.join(zz),flush=True)
    assert sum(seen.values())==29
    print('exact resultant degrees',[x.degree() for x in Rs],
          '; complete joint reduced gamma degree',Gamma.degree(),'; complete gamma fields',
          len(fs),'; pole factors',sum(seen.values()),flush=True)
    print(f'Finite all-clock chart and residue degeneracy atlas checked ({monotonic()-start:.3f}s).')
if __name__=='__main__':verify()
