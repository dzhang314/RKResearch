"""One literal early Gauss contact, mixed affine-coprime genuine quintic, true silent8."""
from flint import fmpq as Q, fmpq_poly as P, fmpq_mpoly_ctx, fmpq_mat
from functools import lru_cache
from time import monotonic
from itertools import product

C=fmpq_mpoly_ctx.get(('t','u','aG','r','s'),ordering='lex')
t,u,G,r,s=C.gens()
zero=C.constant(0); one=C.constant(1)
L2=(Q(1,6),-1,1)
L3=(-Q(1,20),Q(3,5),-Q(3,2),1)
L4=(Q(1,70),-Q(2,7),Q(9,7),-2,1)
def bare(a,v):
    P=zero
    for k in reversed(a):P=P*v+k
    return P
tmin=t*t-Q(1,2); umin=u**3-4*u*u-u+2; Gmin=bare(L4,G)
def red(A):
    if isinstance(A,(int,Q)):return C.constant(A)
    return ((A%tmin)%umin)%Gmin
def e(a,v):return red(bare(a,v))
def coef(A,i,j):
    return C.from_dict({k[:i]+(0,)+k[i+1:]:v for k,v in A.to_dict().items() if k[i]==j})
def at(A,i,v):
    P=zero
    for j in range(A.degrees()[i],-1,-1):
        P=red(P*v+coef(A,i,j))
    return P

def inv(A):
    assert A and A.degrees()[3:]==(0,0)
    B=[(i,j,k,0,0) for i,j,k in product(range(2),range(3),range(4))]
    cols=[red(A*C.from_dict({b:1})).to_dict() for b in B]
    M=fmpq_mat([[col.get(b,0) for col in cols] for b in B])
    r0=fmpq_mat([[int(j==0)] for j in range(len(B))])
    Y=M.solve(r0)
    R=C.from_dict({b:Y[j,0] for j,b in enumerate(B) if Y[j,0]})
    assert red(R*A)==1
    return R

def rem(A,B,i):
    N=B.degrees()[i]
    L=coef(B,i,N)
    if L==1:IL=one
    else:IL=inv(L)
    X=C.gens()[i]
    V=zero
    P=A
    while P and P.degrees()[i]>=N:
        n=P.degrees()[i]
        k=red(coef(P,i,n)*IL)*X**(n-N)
        V+=k
        P=red(P-k*B)
        assert not P or P.degrees()[i]<n
    assert red(V*B)+P==A
    return V,P

def quo(A,B,i):
    q,r=rem(A,B,i)
    assert not r
    return q

def hrow(X,n):
    h=[one]+[zero]*n
    for a in X:
        for j in range(1,n+1):
            h[j]=red(h[j]+a*h[j-1])
    return h

def det(rows):
    n=len(rows)
    A={0:one}
    for row in rows:
        B={}
        for b,q in A.items():
            for j,v in enumerate(row):
                if (b>>j)&1 or not v:continue
                c=b|(1<<j)
                sg=(-1)**((b>>(j+1)).bit_count())
                B[c]=B.get(c,zero)+sg*red(q*v)
        A=B
    return A.get((1<<n)-1,zero)

def resultant(A,B,i):
    m,n=A.degrees()[i],B.degrees()[i]
    a=[coef(A,i,j) for j in range(m,-1,-1)]
    b=[coef(B,i,j) for j in range(n,-1,-1)]
    rows=[([zero]*j+a+[zero]*(n-1-j)) for j in range(n)]
    rows.extend([zero]*j+b+[zero]*(m-1-j) for j in range(m))
    assert len(rows)==m+n and all(len(row)==len(rows) for row in rows)
    return det(rows)

@lru_cache(None)
def model(front,slot):
    a,b,m=map(red,(2+2*t,2-2*t,zero) if front=='star' else (2+2*t,3+4*t,(1+6*t)/2))
    ha,hb=map(red,((a-1)/2,(b-1-m)/2))
    A0,F0,hG,hF=(a,b,ha,hb) if slot==2 else (b,a,hb,ha)
    gamma=red(G*inv(A0))
    assert red(gamma*A0)==G
    F=red(gamma*F0)
    assert not e(L4,G)
    h4den=red(-Q(4,3)+2*(a+b)-2*a*b)
    H4=e([red(q*inv(h4den)) for q in (a*b,-a-b-a*b,1+(a+b)/2,-Q(1,3))],s)
    assert at(H4,4,a)==ha and at(H4,4,b)==hb
    beta0=red(hG*(G-r)*inv(e(L3,G)))
    base=red((hF*(F-r)-beta0*e(L3,F))*inv(e(L4,F)))
    S0=red(base*e(L4,s)+beta0*e(L3,s))
    Sv=red((s-F)*e(L4,s))
    x=red(1-gamma);c=red(x-gamma*u);k=red(1+2*u-u*u)
    a1=red(2*(x-r)*at(Sv,4,c)-k*(c-r)*at(Sv,4,x))
    b1=red(2*(x-r)*at(S0,4,c)-k*(c-r)*at(S0,4,x))
    assert [P.degrees()[3:] for P in (a1,b1)]==[(1,0),(2,0)]
    S=red(a1*S0-b1*Sv)
    assert S.degrees()[3:]==(2,5) and coef(S,4,5)==-b1
    for y,h in ((G,hG),(F,hF)):
        assert at(S,4,y)==red(a1*(y-r)*h)
    Sx,Sc=[at(S,4,v) for v in (x,c)]
    assert not red(2*(x-r)*Sc-k*(c-r)*Sx)
    Q4=quo(red(at(S,4,gamma*s)-a1*(gamma*s-r)*H4),red((s-a)*(s-b)),4)
    assert Q4.degrees()[3:]==(2,3)

    LG=quo(e(L4,s),s-G,4)
    K=red((s-r)**2*LG)
    assert K.degrees()[3:]==(2,5)
    fs=(S,red(s*S),K,red(s*s*S))
    Z=(F,c,x,red(gamma*s))
    rows=[]
    for j in range(4):
        h=hrow(Z[:j+1],7-j)
        rows.append([red(sum(coef(P,4,l+j)*z for l,z in enumerate(h))) for P in fs])
    D=det(rows)
    assert D.degrees()[3:]==(8,4)
    Dg=red((r-F)*(r-c)*(r-x))
    D1=quo(D,Dg,3)
    assert D1.degrees()[3:]==(5,4)
    ts=monotonic()
    R=resultant(Q4,D1,4)
    print(front,slot,'u-silent tail slopes',a1.degrees()[3:],b1.degrees()[3:],
          'true D after nonpole factor',D1.degrees()[3:],'raw r projection degree',R.degrees()[3],
          'resultant secs',monotonic()-ts,flush=True)
    return R,(gamma,a,b,ha,hb,H4,x,c,F,k), (S,LG,K,Q4,D1),(a1,b1,beta0,G-r,F-r,x-r,c-r,at(S,4,r))

if __name__=='__main__':
    ts=monotonic()
    for md in product(('star','arithmetic'),(2,3)):
        model(*md)
    print('elapsed',monotonic()-ts)
