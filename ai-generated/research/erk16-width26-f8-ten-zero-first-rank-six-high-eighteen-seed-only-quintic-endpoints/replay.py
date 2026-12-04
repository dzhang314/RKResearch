# Exact proof for the q=1 endpoint-factor subcase.
from itertools import combinations
from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly

R=fmpq_mpoly_ctx.get(("a","b","u"))
a,b,u=R.gens()
Z,O=R.constant(0),R.constant(1)
Avar=fmpq_poly([0,1])
One=fmpq_poly([1])
Zero=fmpq_poly([])
BASE=[fmpq(3,7)*a**4,-fmpq(8,7)*a**3,Z,Z,O]
UCO=[fmpq(2,5)*a**4,-fmpq(6,5)*a**3,Z,a,Z]
VCO=[fmpq(3,10)*a**4,-fmpq(6,5)*a**3,a*a,Z,Z]

def right(P):
    return sum(x*((1-b**(i+2))/(i+2)-(1-b**(i+3))/(i+3))
               for i,x in enumerate(P))
def right_coeffs():
    out=[]
    for P in (BASE,UCO,VCO):
        T=right(P)
        assert T%(b-1)**2==0
        out.append(T//(b-1)**2)
    C,U,D=out
    assert D%a**2==0
    return C,U,D,D//a**2

def split(P):
    O0=[Z,Z]
    for (i,j,k),c in P.terms():
        assert k<=1
        O0[k]+=c*a**i*b**j
    return O0

def mult(P,Q):
    out=[Z]*(len(P)+len(Q)-1)
    for i,x in enumerate(P):
        for j,y in enumerate(Q):out[i+j]+=x*y
    return out

def matrices(J):
    F0=mult(J,[a*b,-(a+b),O])
    P=[[sum(x/((i+j+k+2)*(i+j+k+3)) for k,x in enumerate(F0))
        for j in range(3)] for i in range(6)]
    M=[[split(x)[0] for x in row]+[split(x)[1] for x in row] for row in P]
    return P,M

def det(A):
    B=[row[:] for row in A]
    n=len(B); last=O; sign=1
    for k in range(n-1):
        i=next((i for i in range(k,n) if B[i][k]),None)
        if i is None:return Z
        if i!=k:B[i],B[k]=B[k],B[i];sign=-sign
        p=B[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                x=p*B[i][j]-B[i][k]*B[k][j]
                assert x%last==0
                B[i][j]=x//last
            B[i][k]=Z
        last=p
    return sign*B[-1][-1]

def wedges(M):
    for I in ((0,1,2,3,4),(0,1,2,3,5)):
        C=[(-1)**j*det([[M[i][k] for k in range(6) if k!=j] for i in I]) for j in range(6)]
        for i,j in combinations(range(3),2):yield C[i]*C[j+3]-C[j]*C[i+3]

def trim(L):
    while L and not L[-1]:L.pop()
    return L
def invert(q):
    g,k,h=q.xgcd(F)
    assert g==1
    return k
def gcdp(A,B):
    while B:
        A0=A[:]
        b=invert(B[-1])
        while len(A0)>=len(B):
            j=len(A0)-len(B)
            x=(A0[-1]*b)%F
            for i,y in enumerate(B):A0[i+j]=(A0[i+j]-x*y)%F
            trim(A0)
        A,B=B,A0
    if A:
        a=invert(A[-1])
        A=[(x*a)%F for x in A]
    return A
def coeffs_b(P):
    if not P:return []
    T=[Zero]*(P.degrees()[1]+1)
    for (i,j,k),c in P.terms():
        assert k==0
        T[j]=(T[j]+c*powA[i])%F
    return trim(T)
def coeffs_u_with_b(P):
    if not P:return []
    T=[Zero]*(P.degrees()[2]+1)
    for (i,j,k),c in P.terms():
        T[k]=(T[k]+c*powA[i]*powB[j])%F
    return trim(T)
def addp(A,B):
    T=[Zero]*max(len(A),len(B))
    for i,y in enumerate(A):T[i]=y
    for i,y in enumerate(B):T[i]=(T[i]+y)%F
    return trim(T)
def negp(A):return [-y for y in A]
def mulp(A,B):
    if not(A and B):return []
    T=[Zero]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B):T[i+j]=(T[i+j]+x*y)%F
    return trim(T)
def evalp(A,x):
    y=Zero
    for q in reversed(A):y=(x*y+q)%F
    return y
def divlin(A,x):
    assert evalp(A,x)==0
    T=[Zero]*(len(A)-1)
    y=Zero
    for i in reversed(range(1,len(A))):
        y=(x*y+A[i])%F
        T[i-1]=y
    return T
def check_pencil_at_b(bv):
    global powB
    powB=[One]
    for _ in range(100):powB.append((powB[-1]*bv)%F)
    LL=[[coeffs_u_with_b(q) for q in row] for row in S]
    I0=[]
    for i,j,k in combinations(range(6),3):
        R0,R1,R2=LL[i],LL[j],LL[k]
        U=[]
        for i0 in range(3):
            i1,i2=(i0+1)%3,(i0+2)%3
            U=addp(U,mulp(R0[i0],addp(mulp(R1[i1],R2[i2]),negp(mulp(R1[i2],R2[i1])))))
        I0=gcdp(I0,U)
    assert I0==[One],I0

def pure_a(Q):
    R0=[0]*(Q.degrees()[0]+1)
    for (i,j,k),c in Q.terms():
        assert j==k==0
        R0[i]=c
    return fmpq_poly(R0)
def check_projected(F_, P0, Ws):
    global F,powA
    F=F_/F_[F_.degree()]
    powA=[One]
    for _ in range(200):powA.append((powA[-1]*Avar)%F)
    H=coeffs_b(P0)
    for W in Ws:H=gcdp(H,coeffs_b(W))
    raw_degree=len(H)-1
    for x in (One,powA[1]):
        while len(H)>1 and evalp(H,x)==0:H=divlin(H,x)
    tail_degree=len(H)-1
    if tail_degree==1:
        q=-(H[0]*invert(H[1]))%F
        check_pencil_at_b(q)
    else:
        assert tail_degree==0, H
    return raw_degree,tail_degree


from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, fmpz
def check_fast(f,P,WW):
    global F,powA,powB
    F=f/f[f.degree()]
    deg=F.degree()
    powA=[One]
    for _ in range(100):powA.append((powA[-1]*Avar)%F)
    if deg==3:
        t=One
    else:
        assert deg==5
        t=fmpq_poly([fmpq(1,4),fmpq(5,16),-fmpq(53,392),-fmpq(99,3920),-fmpq(1,980)])
    p=10000000141
    assert fmpz(p).is_prime()
    Ctx=fmpz_mod_poly_ctx(p)
    def red(v):
        return int(v.p)*pow(int(v.q),-1,p)%p
    Fmod=Ctx([red(c) for c in F.coeffs()])
    assert Fmod.degree()==deg and [(z.degree(),e) for z,e in Fmod.factor()[1]]==[(deg,1)]
    Actx=fq_default_ctx(modulus=Fmod)
    Bctx=fq_default_poly_ctx(Actx)
    Ar=Actx.gen()
    def reduce_coeff(P):
        return sum((red(v)*Ar**i for i,v in enumerate(P.coeffs())),Actx.zero())
    polys=[]
    for V in [P]+WW:
        L=coeffs_b(V)
        assert evalp(L,t)==0 and evalp([(i+1)*x for i,x in enumerate(L[1:])],t)==0
        Q=Bctx([reduce_coeff(q) for q in L]);polys.append(Q)
    assert polys[0].degree()==len(coeffs_b(P))-1==21
    G=polys[0]
    for V in polys[1:]:G=G.gcd(V)
    assert G==Bctx([-reduce_coeff(t),Actx.one()])**2
    if deg==3:
        print("degree-3 a field: exact common b factor (b-1)^2, killed",flush=True)
    else:
        check_pencil_at_b(t)
        print("degree-5 a field: exact double b root, true pencil gcd 1",flush=True)

def exceptional(C,U,D,D0):
    # D(a,b)=0 requires either U != 0 or C=U=0.
    assert U%a==0
    G=D0.resultant(U//a,"b").gcd(D0.resultant(C,"b"))
    assert G==(a-1)**4
    J=[U*(p+u*v)-C*w for p,w,v in zip(BASE,UCO,VCO)]
    global S
    S,M=matrices(J)
    P=det(M)
    W=list(wedges(M))
    G=D0.resultant(P,"b")
    assert G.degrees()==(135,0,0)
    RR=[D0.resultant(w,"b") for w in W]
    assert [x.degrees()[0] for x in RR]==[242,240,237,242,240,237]
    for Q in RR:G=G.gcd(Q)
    K=12*a**3+40*a**2+100*a-125
    assert G==(a**42*(a-1)**24*K**3)/1728
    assert [(q.degrees()[0],e) for q,e in K.factor()[1]]==[(3,1)]
    assert check_projected(pure_a(K),D0,[P]+W)==(1,1)
    print("zero v coefficient: only cubic field (a != 0,1), b=3a/5, true pencil gcd 1",flush=True)

def generic(C,U,D,D0):
    J=[D*(p+u*w)-(C+u*U)*v for p,w,v in zip(BASE,UCO,VCO)]
    global S
    S,M=matrices(J)
    P=det(M)
    F0=a**17*D0**3
    assert P.degrees()==(43,30,0) and P%F0==0
    P//=F0
    assert P.degrees()==(20,21,0)
    W=[]
    for w in wedges(M):
        assert w
        while w%a==0:w//=a
        while w%D0==0:w//=D0
        assert w.degrees()==(40,35,0)
        W.append(w)
    Q5=4*a**5+43*a**4+124*a**3-70*a**2-1960*a+1715
    Q3=4*a**3-30*a**2+60*a-35
    E0=P.resultant(W[2],"b")
    assert E0.degrees()==(1298,0,0)
    E1=P.resultant(W[4],"b")
    assert E1.degrees()==(1315,0,0)
    G=E0.gcd(E1)
    assert G==a**40*(a-1)**60*Q3**8*Q5**4/16777216
    print("nonzero v coefficient: projection degrees 1298,1315, gcd degree",G.degrees()[0],flush=True)
    for F1 in (Q5,Q3):
        check_fast(pure_a(F1),P,W)

if __name__=="__main__":
    C,U,D,D0=right_coeffs()
    exceptional(C,U,D,D0)
    generic(C,U,D,D0)
