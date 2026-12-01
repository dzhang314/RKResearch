"""Actual finite residue fibres of the four noncollision projection factors."""
from flint import nmod_poly, fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
from modular import pol
from jacobi import jacobi_mod
from nodal import det

def main():
 p=1000000007
 for k in [82062379,p-82062379]:
    assert (k*k-3)%p==0
    C,P,D,N,G=pol(p,k)
    l,h=C.gens()
    m=jacobi_mod(p,k)
    mixed=det([m[j] for j in (0,1,2,4)])
    z=P[0].resultant(P[1],1).gcd(P[0].resultant(P[2],1))
    cases=[]
    print('split root',k)
    for f,e in z.factor()[1]:
        d=f.degrees()[0]
        if f==l or f==l+1: continue
        assert e==1
        cases.append(d)
        assert all(j==0 for i,j in f.to_dict())
        F=nmod_poly([int(f.to_dict().get((i,0),0)) for i in range(d+1)],p)
        _,fs=F.factor()
        assert fs==[(F,1)]
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in F.coeffs()]),var='L',fq_type='FQ_NMOD')
        KH=fq_default_poly_ctx(K)
        L=K.gen()
        powers=[K.one()]
        for i in range(1,1+max(x.degrees()[0] for x in P+[D,mixed])):powers.append(powers[-1]*L)
        def ev(g):
            co=[K.zero() for _ in range(g.degrees()[1]+1)]
            for (i,j),a in g.to_dict().items(): co[j]+=int(a)*powers[i]
            return KH(co)
        orig=[ev(g) for g in P]
        inter=orig[0].gcd(orig[1]).gcd(orig[2])
        DD=ev(D)
        assert inter.degree()==1 and DD % inter==0
        J=ev(mixed)
        assert J % inter !=0
        assert orig[0].degree()==16 and orig[1].degree()==14 and orig[2].degree()==14
        print('factor degree',d,': actual common h degree',inter.degree(),
              'divides Delta; independent Jacobi/cardinal minor is nonzero')
    expected=[4,6,25,25] if k==82062379 else [2,2,3,3,15,15,20]
    assert sorted(cases)==expected
if __name__=='__main__':
 main()
