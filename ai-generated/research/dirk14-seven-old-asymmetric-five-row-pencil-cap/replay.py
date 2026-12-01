"""Complete exact support census of the entire scalar pencil at the guarded ingress."""
from itertools import combinations
from functools import reduce
import sympy as S
from sympy.polys.rings import ring

x=S.symbols('r')
irr=143*x**4-126*x**2+15
K=S.QQ.algebraic_field(S.CRootOf(irr,2))
L=K.poly_ring("t")
T,t=ring("t",K)
assert L.ring==T
R,U=ring("U",L)
Z,O=L.zero,L.one
def q(i,j=1):return L.convert(S.Rational(i,j))
def I(p):return sum((a/(k+1)for (k,),a in p.items()if not k%2),Z)
r=L.convert(K.unit,K)
a=q(3,7)
Y=U**2
W=U*(Y-1)*(Y-a)
j0=-(Y-1)**2*(2*Y+1-3*a)/12
j1=-U**7/7+(1+a)*U**5/5-a*U**3/3
m=j1(1)


def det(A):
    s=1
    A=[list(r)for r in A]
    last=O
    for k in range(len(A)-1):
        j=next((j for j in range(k,len(A))if A[j][k]),None)
        if j is None:return Z
        if j!=k:
            A[k],A[j]=A[j],A[k];s=-s
        t=A[k][k]
        for i in range(k+1,len(A)):
            w=A[i][k]
            for j in range(k+1,len(A)):
                A[i][j]=(t*A[i][j]-w*A[k][j]).exquo(last)
        last=t
    return s*A[-1][-1]
def null4(E):
    A=[r[:]for r in E]; piv=[]
    for j in range(5):
        i=len(piv)
        k=next((k for k in range(i,4)if A[k][j]),None)
        if k is None:continue
        A[i],A[k]=A[k],A[i]
        u=A[i][j]
        A[i]=[x.exquo(u)for x in A[i]]
        for k in range(4):
            if i!=k:
                u=A[k][j]
                A[k]=[x-u*y for x,y in zip(A[k],A[i])]
        piv.append(j)
    assert len(piv)==4
    s=next(j for j in range(5)if j not in piv)
    x=[Z]*5;x[s]=O
    for i,j in enumerate(piv):x[j]=-A[i][s]
    B=R.from_dict({(i,):v for i,v in enumerate(x)})
    assert B
    return B

def mulcol(F,mod):
    re=F%mod
    return [re.get((i,),Z) for i in range(mod.degree())]

def divide_difference(F,mul):
    return sum((v*sum((I(mul*U**i)*U**(j-1-i)for i in range(j)),R.zero)
                for (j,),v in F.items()if j),R.zero)

def run():
    assert not m
    w=[W*(U-r)*U**i for i in range(3)]+[U*(m-j1+r*j0)]
    k0=(U+r)*(Y**2+(r*r-q(15,13))*Y+(30-39*r*r)/143)
    assert all(not I(f*k0)for f in w)
    B=null4([[I(f*U**i)for i in range(5)]for f in w])
    assert all(not I(f*B)for f in w)
    Q=k0+t*B
    P=(U-r)*Q
    H=W*P
    p0=P.get((0,),Z)
    assert p0 and all(not I(f*Q)for f in w)
    raw=divide_difference(H,R.one)
    E=U*raw
    col=[mulcol(E*U**i,P) for i in range(6)]
    den=det(col)
    assert den.degree()==3
    print("Actual quotient multiplication determinant degree: 3.")
    cols=col[:5]
    C=[];N=[];Ks=[]
    for J in (j0,m+j1):
        M=J(1)-J
        K0=I(P*M)
        F=divide_difference(P,U*M)
        Nr=[det(cols+[mulcol(F*U**i,P)])for i in range(3)]
        C.extend([[8*p0*Nr[0],8*p0*Nr[1],den*K0],[8*p0*Nr[1],8*p0*Nr[2],Z]])
        N.extend([Nr[:2],Nr[1:]])
        Ks.append(K0)
    ss=[det([N[i]for i in k])for k in combinations(range(4),2)]
    sa=[det([C[i]for i in k])for k in combinations(range(4),3)]
    g=lambda ls:reduce(lambda s,f:s.gcd(f),ls,Z)
    def clear(poly,guard):
        assert poly
        while True:
            w=poly.gcd(guard)
            if not w.degree():return poly
            poly=poly.exquo(w)
    rank_drop=g(ss)
    consistency=g(sa)
    assert rank_drop.degree()==3 and consistency.degree()==10
    assert clear(rank_drop,den*p0).degree()==0
    print("All six coefficient minors: common degree 3, only live denominator factors.")
    cof=clear(consistency,den*p0).monic()
    assert cof==t
    print("All four augmented support minors: common degree 10, only t=0 remains guarded.")
    val0=K.zero
    ev=lambda poly:poly.get((0,),K.zero)
    assert ev(den) and ev(p0) and all(not ev(p)for p in sa)
    X,V=ring("U",K)
    at=lambda f:X.from_dict({k:ev(v)for k,v in f.items()})
    N0=[[ev(v)for v in row]for row in C]
    i,j=next(ix for ix in combinations(range(4),2)
             if N0[ix[0]][0]*N0[ix[1]][1]-N0[ix[0]][1]*N0[ix[1]][0])
    a,b,y=N0[i]
    c,d,z=N0[j]
    pv=a*d-b*c
    m0=(y*d-b*z)/pv
    m1=(a*z-c*y)/pv
    assert all(a*m0+b*m1==c for a,b,c in N0)
    last=8*(3*V+2)*(m0+m1*V)-(V+1)**2*(V-2)*at(raw)
    Q0=at(Q)
    g0=Q0.gcd(last)
    assert not m0 and not m1
    assert g0==X.one
    print("The exact surviving support solution has zero pooled densities.")
    print("Undivided last-arm guard is coprime to Q5: all five possible last arms fail.")
    print("No local-D1 order twelve anywhere on this guarded exact affine pencil.")

if __name__=='__main__':run()
