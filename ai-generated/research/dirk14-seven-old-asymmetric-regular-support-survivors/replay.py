"""Exact+outward real scalar filtering of every regular algebraic last arm."""
from last_arm import diag,embed,variations,sv
from fractions import Fraction as Q
from flint import arb,fmpq,ctx
import sympy as S

def isolate(seq,K,s,hi0=Q(1),lo0=Q(-1),bits=80):
    cache={}
    def var(u):
        if u not in cache:cache[u]=variations(seq,K.from_sympy(S.Rational(str(u))),s)
        return cache[u]
    P=seq[0]
    target=var(lo0)-var(hi0)
    todo=[(lo0,hi0)]
    out=[]
    while todo:
        a,b=todo.pop()
        n=var(a)-var(b)
        if n<=0:continue
        if n==1 and b-a<Q(1,2**bits):out.append((a,b));continue
        t=(a+b)/2
        while not sv(P,K.from_sympy(S.Rational(str(t)))):t=(a+t)/2
        todo.extend([(a,t),(t,b)])
    assert len(out)==target
    return sorted(out)

def bits_pol(P,br,bits):
    L,R,sg=br
    v=[Q(str(c))for c in P.all_coeffs()]
    while R-L>Q(1,2**bits):
        m=(L+R)/2; a=Q(0)
        for c in v:a=a*m+c
        assert a
        if (a>0)==sg:L=m
        else:R=m
    br[:2]=[L,R]
    return L,R

def iv(ab):
    L,R=ab
    return arb(fmpq(str((L+R)/2)),fmpq(str((R-L)/2)))
def eiv(x,r):
    y=arb(0)
    for a in x.to_list():y=y*r+arb(fmpq(str(a)))
    return y
def poliv(p,x,r):
    z=arb(0)
    for j in range(p.degree(),-1,-1):
        z=z*x+eiv(p.get((j,),p.ring.domain.zero),r)
    return z
def sign(x):
    if x>0:return 1
    if x<0:return -1
    raise ValueError("ball does not determine sign")
def variation(s):
    return sum(x!=y for x,y in zip(s,s[1:]))
def qiv(P,r):
    return [eiv(P.get((j,),P.ring.domain.zero),r) for j in range(P.degree()+1)]
def add0(f,g):
    return [(f[i]if i<len(f)else arb(0))+(g[i]if i<len(g)else arb(0))for i in range(max(len(f),len(g)))]
def mul0(f,g):
    w=[arb(0)]*(len(f)+len(g)-1)
    for i,p in enumerate(f):
        for j,q in enumerate(g):w[i+j]+=p*q
    return w

def valu(p,x):
    y=arb(0)
    for c in p[::-1]:y=y*x+c
    return y

def rem(P,Q):
    a=P[:]
    sign(Q[-1])
    while len(a)>=len(Q):
        d=a[-1]/Q[-1]
        j=len(a)-len(Q)
        for i,c in enumerate(Q[:-1]):a[j+i]=a[j+i]-d*c
        a.pop()
    return a

def sturm_iv(Q):
    sign(Q[-1])
    P=[i*v for i,v in enumerate(Q)if i]
    A,list0,list1=Q,[],[]
    while True:
        list0.append(sign(valu(A,arb(-1))))
        list1.append(sign(valu(A,arb(1))))
        if len(A)==1:break
        A,P=P,[-c for c in rem(A,P)]
    return variation(list0)-variation(list1)

def dd(H):
    I=lambda j:arb(1)/(j+1) if j%2==0 else arb(0)
    return [sum((H[i]*I(i-1-j)for i in range(j+1,len(H))),arb(0))
            for j in range(len(H)-1)]
def coprime(F,G):
    A,B=F,G
    while len(B)>1:A,B=B,rem(A,B)
    assert len(B)==1
    sign(B[0])
    return True

def certificate_bracket(x):
    lo,hi=x[:2]
    n=(lo+hi)*10**7/2
    k=n.numerator//n.denominator
    assert Q(k,10**7)<lo<=hi<Q(k+1,10**7)
    return (k,k+1)

def restore_det(x):
    c=(arb(1)-x)/2
    sites=[arb(fmpq(1,5)),arb(fmpq(2,5)),c]
    M=[[u*(u-1)*(u**j-arb(fmpq(6,(j+2)*(j+3)))) for u in sites]
             for j in range(1,4)]
    return sum((M[0][i]*(M[1][j]*M[2][k]-M[1][k]*M[2][j])
                       for i,j,k in ((0,1,2),(1,2,0),(2,0,1))),arb(0))

def watch():
    K,nr,A,pol,Q0,Q1,ss=diag()
    ctx.prec=512
    pos=[]
    for i,(br,s) in enumerate(embed(K,nr)):
        roots=isolate(ss,K,s,bits=120)
        for j,sbox in enumerate(roots):
            pr=iv(bits_pol(nr,br,180))
            am=eiv(A,pr)
            assert am>arb(fmpq(15,100)) and am<arb(fmpq(16,100))
            qq=iv(sbox)
            z=-poliv(Q0,qq,pr)/poliv(Q1,qq,pr)
            assert z.is_finite()
            q0=qiv(Q0,pr)
            q1=[p*z for p in qiv(Q1,pr)]
            poly=add0(q0,q1)
            count=sturm_iv(poly)
            if count==5:
                assert -1<pr<1 and -1<qq<1
                sign(z-pr)  # genuinely asymmetric
                for x in [pr,qq,qq+arb(fmpq(2,3)),qq-pr]:
                    sign(x)
                pair=am.sqrt()
                P=mul0([-pr,arb(1)],poly)
                for g in [pr,arb(0),pair,-pair,arb(fmpq(1,5)),
                         arb(fmpq(3,5)),arb(fmpq(3,5)).sqrt(),-arb(fmpq(3,5)).sqrt()]:
                    sign(valu(poly,g))
                for x in [pair,-pair,arb(fmpq(1,5)),arb(fmpq(3,5)),
                           arb(fmpq(3,5)).sqrt(),-arb(fmpq(3,5)).sqrt()]:
                    sign(x-pr)
                sign(restore_det(pair));sign(restore_det(-pair))
                H=mul0(mul0([arb(0),arb(-1),arb(0),arb(1)],[-am,arb(0),arb(1)]),P)
                assert coprime(H,dd(H))
                pos.append((i,j))
            print("Root interval pair / 10^7:",
                  i,j,certificate_bracket(br),certificate_bracket(sbox),
                  "; proper Q5 roots",count)
    assert pos==[(1,0),(1,2),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)]
    print("Eight guarded real scalar/five-row survivors:",pos)
    print("No actual 20-row completion or new order assertion.")

if __name__=="__main__":
    watch()
