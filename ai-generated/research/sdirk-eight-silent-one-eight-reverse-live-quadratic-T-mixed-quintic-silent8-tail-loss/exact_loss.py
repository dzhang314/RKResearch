"""Exact degree-518 norm and original-field guard deflation, no stored norm."""
from loss_model import *
from residue_projection import exact_quiet
from flint import fmpz_mpoly_ctx,fmpq_mpoly_ctx,nmod_poly
from math import lcm

X=fmpz_mpoly_ctx.get(('v','u','g','r'),ordering='lex');VX,UX,GX,RX=X.gens()
I=fmpz_mpoly_ctx.get(('v','u','g'),ordering='lex');VI,UI,GI=I.gens()
V2X=VX**2-2; U3X=UX**3-4*UX*UX-UX+2
V2I=VI**2-2; U3I=UI**3-4*UI*UI-UI+2
QF=fmpq_mpoly_ctx.get(('v','u','g'),ordering='lex');VF,UF,GF=QF.gens()
V2F=VF**2-2; U3F=UF**3-4*UF*UF-UF+2
q1=QF.constant(1)

def ints(F,i,ctx):
    # Map original t^j to v^j/2^j with v=2t; retain the exact embedded degree-six field.
    dic={e:a/(2**e[0]) for e,a in F.to_dict().items()}
    m=max(e[i] for e in dic)
    den=lcm(*(int(a.denominator) for a in dic.values()))
    R=[{} for _ in range(m+1)]
    for e,a in dic.items():
        w=a*den;assert w.denominator==1
        b=e[:i]+e[i+1:] if i==4 else e[:3]
        if i==3:assert e[4]==0
        R[e[i]][b]=int(w.numerator)
    return [ctx.from_dict(d) for d in R],den

def resdet(A,B):
    m,n=len(A)-1,len(B)-1
    R=[]
    for D,v in ((A,n),(B,m)):
        for i in range(v):
            R.append({i+j:z for j,z in enumerate(reversed(D)) if z})
    zero=A[0]*0
    cur={0:zero+1}
    for k,row in enumerate(R):
        nxt={}
        for v,b in cur.items():
            for j,a in row.items():
                p=1<<j
                if v&p:continue
                c=((a*b)%V2X)%U3X
                if (v>>(j+1)).bit_count()&1:c=-c
                nxt[v|p]=nxt.get(v|p,zero)+c
        cur={i:v for i,v in nxt.items() if v}
        print('s-Sylvester row',k+1,'/',m+n,'partial minors',len(cur),flush=True)
    assert len(cur)==1
    return next(iter(cur.values()))

def irows(F):
    A=[{} for _ in range(F.degrees()[3]+1)]
    for (v,u,g,r),a in F.to_dict().items():A[r][v,u,g]=a
    return [I.from_dict(x) for x in A]

def norm2(A,B):
    a0,a1,l=A
    mul=lambda a,b:((a*b)%V2I)%U3I
    z0=mul(a0,l)
    def step(P):
        p,q=P
        return -mul(q,z0),p-mul(q,a1)
    V=(B[-1],I.constant(0)); L=I.constant(1)
    for j,c in enumerate(reversed(B[:-1]),1):
        L=mul(L,l)
        p,q=step(V)
        V=(p+mul(L,c),q)
    Y=step(V)
    return mul(V[0],Y[1])-mul(V[1],Y[0]),L

def redf(a):return (a%V2F)%U3F
def mul(a,b):return redf(a*b)
def lift(A):return QF.from_dict(A.to_dict())
def tofield(A):
    assert all(not(i or j) for _,_,_,i,j in A.to_dict())
    return QF.from_dict({(i,j,k):Q(z)/(2**i) for (i,j,k,_,_),z in A.to_dict().items()})
def top(A,n):
    return QF.from_dict({e:q for e,q in A.to_dict().items() if e[2]<n})
def rev(A,n):
    D={(i,j,n-k):q for (i,j,k),q in A.to_dict().items()}
    assert all(k>=0 for _,_,k in D)
    return QF.from_dict(D)
def inverse(A):
    assert A.degrees()[2]==0
    z=C.from_dict({(i,j,0,0,0):q*(2**i) for (i,j,k),q in A.to_dict().items() if k==0})
    y=tofield(inv_constant(z))
    assert mul(A,y)==q1
    return y
def leading(A):
    n=A.degrees()[2]
    return top(rev(A,n),1)
def monic(A):
    return mul(A,inverse(leading(A))) if A else A
def division(A,B):
    assert B
    zero=QF.constant(0)
    if not A:return zero,zero
    n,m=A.degrees()[2],B.degrees()[2]
    if n<m:return zero,A
    b=rev(B,m); inv=inverse(top(b,1)) if top(b,1)!=q1 else q1
    k=n-m+1
    h=inv;j=1
    while j<k:
        j=min(j*2,k)
        h=top(mul(h,2-top(mul(b,h),j)),j)
    x=rev(top(mul(top(rev(A,n),k),h),k),k-1)
    y=A-mul(x,B)
    assert not y or y.degrees()[2]<m
    return x,y
def gcd(A,B):
    while B:
        R=division(A,B)[1];A,B=B,monic(R)
    return monic(A)

def split_p(A,p,t0,u0):
    def hres(f,der,a,m0):
        M=p
        while M<m0:
            M*=p
            a=(a-f(a)*pow(der(a),-1,M))%M
        return a
    def e_p(n):
        k=0
        while not n%p:n//=p;k+=1
        return k
    if all(int(d.denominator)%p for d in A.to_dict().values()):
        e=0
    else:
        e=max(e_p(int(d.denominator)) for d in A.to_dict().values())
    E=p**e;M=E*p
    v0=hres(lambda x:x*x-2,lambda x:2*x,2*t0%p,M)
    u0=hres(lambda x:x**3-4*x*x-x+2,lambda x:3*x*x-8*x-1,u0,M)
    a=[0]*(A.degrees()[2]+1)
    for (i,j,k),q in A.to_dict().items():
        y=q*E
        a[k]=(a[k]+int(y.numerator)*pow(int(y.denominator),-1,M)*pow(v0,i,M)*pow(u0,j,M))%M
    assert all(not n%E for n in a)
    return nmod_poly([n//E for n in a],p)

@lru_cache(None)
def original(front):
    (W,H,L,K),(S,F,V,R,D,KK)=setup(front)
    h,dh=ints(H,4,X);k0,dk=ints(K,4,X);w,dw=ints(W,3,I)
    assert all(d%1031 for d in (dh,dk,dw))
    I0=resdet(h,k0)
    assert I0.degrees()[2:]==(129,10)
    N,l=norm2(w,irows(I0))
    assert N and l
    Nv,lv=lift(N),lift(l)
    U,re=division(Nv,lv)
    assert not re and U.degrees()[2]==518
    U=monic(U)
    print(front,'exact primary degree',U.degrees()[2],'from norm degree',N.degrees()[2],
          'and leading power degree',l.degrees()[2],flush=True)
    A,B,mt,ha,hb,a,b,c,x,d,k,H4=anchors(front)
    _,_,_,(J0,J1,J2)=head(front)
    A9=divide(at(S,4,a),red(g*(x-a)*(c-a)))
    C9=divide(at(S,4,c),red(g*(c-a)*(c-b)))
    assert A9.degrees()[2]==C9.degrees()[2]==J2.degrees()[2]==9
    def mp(P,n):
        x=monic(tofield(P));z=q1
        while n:
            if n&1:z=mul(z,x)
            n//=2
            if n:x=mul(x,x)
        return z
    divisor=q1
    for P,e in ((g,23),(x-a,20),(x-b,20),(J2,6),(A9,6),(C9,14)):
        divisor=mul(divisor,mp(P,e))
    assert divisor.degrees()[2]==297
    U0=U
    U,rr=division(U,divisor)
    assert not rr and U.degrees()[2]==221 and mul(U,divisor)==U0
    print(front,'exact permitted deflation 23+20+20+54+54+126, retained degree 221',flush=True)
    for tt in (279,752):
        p=1031;u=316
        P=exact_quiet(front,p,tt,u)[0];P=P*pow(int(P.leading_coefficient()),-1,p)
        assert split_p(U0,p,tt,u)==P
        Q0=split_p(U,p,tt,u);assert Q0.degree()==U.degrees()[2]
        G=Q0
        for xx in exact_quiet(front,p,tt,u)[1:]:G=G.gcd(xx)
        from residue_tools import factors
        print(front,tt,'retained reduced gamma degree',G.degree(),
              'factors',[(f.degree(),e) for f,e in factors(G)],flush=True)
    return U

if __name__=='__main__':
    for f in ('star','arithmetic'):original(f)
