"""Independent stdlib verification of all rational shares, 2399 row correspondences,
and 1659 integer polynomial quotient identities. No finite-place evaluation."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json,gzip,sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
def load(p):return json.loads(gzip.decompress(Path(p).read_bytes()))
def run(full,comp):
    f=load(full);c=load(comp);at=f['atoms'];rid=c['originalAtom'];pool=[at[j] for j in rid];rat=c['share'];rows=c['rows']
    assert len(rat)==len(at) and len(pool)==384 and len(rows)==553
    for s,(r,u,v) in enumerate(rat):
        assert 0<v and 40320%v==0
        A=at[s];B=pool[r]
        for x,y in zip(A[1:],B[1:]):
            for k in range(8):
                a=x[k] if k<len(x) else 0;b=y[k] if k<len(y) else 0
                assert a*v*B[0]==b*u*A[0]
    N0=40320**2;zero=f['roles']['zero'];null=rat[zero][0]
    assert not any(pool[null][1:])
    seen=set()
    for (n,rs),(name,den,mu,ix) in zip(f['raw'],c['cases'],strict=True):
        assert n==name and den>0 and N0%den==0
        L=Counter()
        for coeff,a,b in rs:
            i,u,d=rat[a];j,v,e=rat[b]
            if i!=null and j!=null:
                L[tuple(sorted((i,j)))]+=coeff*u*v*(N0//(d*e))
        if ix>=0:
            assert mu!=0 and ix<len(rows)
            seen.add(ix)
            for t,i,j in rows[ix]:L[tuple(sorted((i,j)))]-=t*mu*(N0//den)
        else:assert ix==-1 and mu==0
        assert all(x==0 for x in L.values()),name
    assert len(seen)==553
    D=f['D8'];assert len(D)==9 and f['C3']==[4,3,-6,1]; mul=f['PAY'];assert mul==D[-1]**7
    red=[[1,0,0],[0,1,0],[0,0,1],[-4,-3,6],[-24,-22,33]]
    total=0;zmax=0
    for ix,(row,(N,bits,claimed)) in enumerate(zip(rows,c['windows'],strict=True)):
        polys=[[0]*15 for _ in range(3)];colNorm=[0,0,0];work=0
        for a,i,j in row:
            p=pool[i];q=pool[j];div=p[0]*q[0];assert div>0 and N%div==0
            for h,P in enumerate(p[1:]):
                for k,Q in enumerate(q[1:]):
                    if not P or not Q:continue
                    conv=[0]*(len(P)+len(Q)-1)
                    for l,w in enumerate(P):
                        for m,x in enumerate(Q):conv[l+m]+=w*x
                    for g,r in enumerate(red[h+k]):
                        if r:
                            work+=1;t=a*r*(N//div)
                            for j0,w in enumerate(conv):polys[g][j0]+=t*w
                            colNorm[g]+=abs(t)*sum(map(abs,P))*sum(map(abs,Q))
        assert work==claimed
        total+=work
        for g,P in enumerate(polys):
            Q=[mul*w for w in P];vh=[0]*7
            for j in reversed(range(7)):
                v,r=divmod(Q[j+8],D[8]);assert not r;vh[j]=v
                for k,x in enumerate(D):Q[j+k]-=v*x
            assert not any(Q)
            expected=max(2,(mul*colNorm[g]+sum(map(abs,D))*sum(map(abs,vh))).bit_length()+1)
            # The public window bound pays multiplier in each expression.
            assert expected==bits[g] and all(abs(v)<(1<<(bits[g]-1)) for v in vh)
            zmax=max(zmax,expected)
    assert total==30154
    print('all 15384 rational scalar coordinates, 2399 raw-to-shared rows and 553 nonempty identities verified')
    print('exact integer quotient identities',3*len(rows),'under one degree-eight modulus; integer product terms',total)
if __name__=='__main__':run(*sys.argv[1:])
