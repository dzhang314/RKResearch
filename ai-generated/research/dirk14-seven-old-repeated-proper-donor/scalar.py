"""Exact asymmetric ten-visible-site rule and true seven-output scalar reads."""
from sympy import Poly,Symbol,Rational,QQ
from flint import fmpq,fmpq_poly,fmpq_mat,arb,ctx
from itertools import combinations
q=fmpq
U=fmpq_poly([0,1]);O=fmpq_poly([1]);B=U*U-1
I=lambda p:sum((a/(i+1)for i,a in enumerate(p.coeffs())if not i%2),q(0))
def J(p):return (p.integral()(1)-p.integral())/2
def prod(p):
    a=O
    for b in p:a*=b
    return a

def numerator(H,Q=O):
    return fmpq_poly([I(fmpq_poly(H.coeffs()[i+1:])*Q)for i in range(H.degree())])

def exact():
    fixed=list(map(q,("-1/2","-1/3","1/3","51/100")))
    r,s,t,v=fixed
    F=B*prod(U-w for w in fixed)
    m=[I(F*U**j)for j in range(8)]
    A=fmpq_mat([[m[i+j]for j in range(4)]for i in range(4)])
    assert A.det()==q(7159656733616,20790953191553466796875)
    c=A.solve(fmpq_mat([[-u]for u in m[4:]]))
    P=fmpq_poly([c[i,0]for i in range(4)]+[q(1)])
    H=F*P;kap=numerator(H)
    assert H[9] and H.gcd(H.derivative()).degree()==H.gcd(kap).degree()==0
    assert all(not I(H*U**j)for j in range(4))
    L=B*(U-r)*(U-s)*(U-t)
    P6=P*(U-r)*(U-v)
    d=I(P6*J(L));assert d
    u=I(P6*J(U*L))/d
    assert u==q(1237838263290730,2536886881044829)
    assert I(P6*J(L*(U-u)))==0
    assert -1<u<1 and H(u) and u not in (q(1,5),q(3,5),q(-1,2)) and u*u!=q(3,5)
    # A nonzero member of the three-restore span cannot vanish at all three live inputs.
    assert I(B*(U-q(1,5))*(U-q(3,5))*(U-u))==q(13366835753670104,63422172026120725)
    T=B*(U-u)*(U-r)*(U-s)
    P7=P6*(U-t)
    nn=[numerator(P7,J(T*U**i))for i in range(2)]
    mu=[s0(r)/P7.derivative()(r)for s0 in nn]
    assert mu[0]==q(-11044934509065596388258662937472,6446503264515738285657265186842405)
    print("Non-reflected exact degree-13 scalar hull; repeated label",r,"and first six-tail co-site",u,flush=True)
    print("The actual later repeat's seven-output weighted q0 read is nonzero; outward stage construction remains separate.",flush=True)
    return fixed,P,H,kap,u,T,P7,nn,mu

def real_nodes(P,H,kap,u,fixed):
    ctx.prec=384
    V=Symbol("V")
    HP=Poly(sum(Rational(str(c))*V**i for i,c in enumerate(P.coeffs())),V,domain=QQ)
    boxes=HP.intervals(eps=Rational(1,10**65))
    assert len(boxes)==4 and all(m==1 for _,m in boxes)
    roots=[]
    for (a,b),m in boxes:
        a,b=q(str(a)),q(str(b))
        assert -1<a<b<1 and P(a)*P(b)<0
        roots.append(arb((a+b)/2)+arb(0,(b-a)/2))
    ss=list(map(arb,[-1,1,*fixed,u]))+roots
    nz=lambda x:x>0 or x<0
    assert all(nz(x-y)for x,y in combinations(ss,2))
    forbid=[arb(q(3,5)).sqrt(),-arb(q(3,5)).sqrt(),arb(q(1,5)),arb(q(3,5))]
    assert all(nz(x-y)for x in ss[2:]for y in forbid)
    def ev(z,x):
        a=arb(0)
        for c in reversed(z.coeffs()):a=x*a+arb(c)
        return a
    for x in ss[:6]+roots:assert nz(ev(kap,x)) and nz(ev(H.derivative(),x))
    print("Four exact isolated proper simple roots and every actual scalar, old/helper and weight guard checked.",flush=True)
    return roots

def necessary_rank(D):
    f,P,H,kap,u,T,P7,nn,mu=D
    W=(U-u)*kap
    assert W.gcd(P7).degree()==0
    cols=[(W*U**i)%P7 for i in range(7)]
    M=fmpq_mat([[c[i]for c in cols]for i in range(7)])
    assert M.det()
    def F(p,j):
        R=(p*nn[j])%P7
        return M.solve(fmpq_mat([[R[i]]for i in range(7)]))[6,0]
    r=f[0]
    K=fmpq_mat([[F(U**i,j),F(U**(i+1),j),r**i*mu[j]]
                 for i in range(2)for j in range(2)])
    assert K.rank()==3
    # Reduce the first three rows only after exact rational evaluation.
    p=65521
    mod=lambda z:int(z.numerator)%p*pow(int(z.denominator),-1,p)%p
    rows=[[K[i,j]for j in range(3)]for i in range(3)]
    assert [[mod(z)for z in row]for row in rows]==[[42307,55736,25828],
        [3694,30114,40216],[55736,54185,52607]]
    assert mod(fmpq_mat(rows).det())==16146
    print("Actual augmented linear-cofactor plus repeat-split padded rank 3/3; leading minor 16146 modulo 65521.",flush=True)
    return K
