"""Exact simple places for both kappa=0 complementary characteristic-zero fibres."""
from reference_d import *
from singular_second import specialise
from flint import nmod_poly

def parts():
    a,m=factorset()
    assert len(m)==1
    b=m[0]
    rr=a.resultant(b,'e')
    rd=rr.to_dict()
    pf=fmpz_poly([rd.get((0,i,0),0)for i in range(rr.degrees()[1]+1)])
    ff=pf.factor()[1]
    assert sorted((f.degree(),n)for f,n in ff)==[(1,5),(10,1),(45,1)]
    assert any(f==fmpz_poly([0,1])for f,k in ff)
    return a,b,[f for f,m in ff if f.degree()>1]

def audit(p,t,ee):
    N=lambda a:nmod_poly(a,p)
    T=N([0,1])
    den=poly(D,ee)%p
    if not den:return
    j=N([int(j(ee,t,0))*pow(132*den%p,-1,p)%p for j in J])
    L1,rem=divmod(j,T-t)
    assert not rem and L1.degree()==4
    if not j(1)or j.gcd(j.derivative())!=1:return
    p1=L1.integral();p1-=int(p1(1))
    g,a,b=((T-1)*L1.derivative()).xgcd(L1)
    assert g==1
    f=(p1*a)%L1
    if any(f[i]for i in (2,3)):return list(map(int,f.coeffs()))

def irreducible(F,p,divs):
    r=nmod_poly([int(v)%p for v in F.coeffs()],p)
    assert r.degree()==F.degree()
    x=nmod_poly([0,1],p)
    y=x
    for k in range(1,F.degree()+1):
        y=y.pow_mod(p,r)
        if k in divs:assert (y-x).gcd(r)==1
    assert y==x

if __name__=='__main__':
    a,b,fs=parts()
    f,g=sorted(fs,key=lambda x:x.degree())
    irreducible(f,181,(2,5))
    irreducible(g,379,(9,15))
    print("Degree 10,45 factors independently irreducible mod 181,379.",flush=True)
    assert describe(fibre(list(map(int,f.coeffs())),[a,b]))==[['0','-1'],['1']]
    print("Degree-10 fibre exact e=d collision.",flush=True)
    p,t,ee=103,77,26
    Q=nmod_poly([int(v)%p for v in g.coeffs()],p)
    assert Q.degree()==45 and not Q(t) and Q.derivative()(t)
    A,B=specialise(a,t,p),specialise(b,t,p)
    assert A.degree()==5 and B.degree()==15 and A.gcd(B)==nmod_poly([-ee,1],p)
    x=audit(p,t,ee)
    assert x==[75,70,86,65]
    print("Simple 103 place, d=77,e=26, nonaffine gate:",x,flush=True)
