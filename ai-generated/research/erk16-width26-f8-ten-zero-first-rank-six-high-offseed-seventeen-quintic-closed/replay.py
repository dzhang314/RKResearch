"""Exact rational/finite-field replay of the live-origin quintic exclusion.

Requires python-flint. Only the three smaller c-resultants are divided in
characteristic zero. The masked resultant remains untrimmed over Q.
"""
from fractions import Fraction as Q
from flint import fmpq, fmpq_mat, fmpq_mpoly_ctx, nmod_mpoly_ctx, nmod_poly

PRIME=10007
assert all(PRIME % d for d in range(2,101))
def orth(n):
    def m(k): return Q(1,(k+2)*(k+3))
    h=fmpq_mat([[fmpq(str(m(i+j))) for j in range(n)] for i in range(n)])
    k=fmpq_mat([[fmpq(str(-m(i+n)))] for i in range(n)])
    e=h.solve(k)
    p=[Q(str(e[j,0])) for j in range(n)]+[Q(1)]
    assert all(sum(p[j]*m(j+k) for j in range(n+1))==0 for k in range(n))
    return p

p6,p7=orth(6),orth(7)
def build(p):
    names=("a","b","c")
    K=nmod_mpoly_ctx.get(names,p,ordering="lex") if p else fmpq_mpoly_ctx.get(names,ordering="lex")
    a,b,c=K.gens()
    Z=K.constant(0)
    O=K.constant(1)
    def rat(q):
        q=Q(q)
        return q.numerator*pow(q.denominator,-1,p)%p if p else fmpq(str(q))
    def ev(f,x):
        result=Z
        for j in f[::-1]:result=result*x+rat(j)
        return result
    def div_x(f,x):
        result=[Z]*(len(f)-1)
        result[-1]=f[-1]
        for j in range(len(result)-2,-1,-1):result[j]=f[j+1]+x*result[j+1]
        return result,f[0]+x*result[0]
    def mul(*factors):
        result=[O]
        for f in factors:
            nxt=[Z]*(len(result)+len(f)-1)
            for i,x in enumerate(result):
                for j,y in enumerate(f):nxt[i+j]=nxt[i+j]+x*y
            result=nxt
        return result
    def integral(f):
        return sum((q*rat(Q(1,j+1)) for j,q in enumerate(f)),Z)

    s6,t6,s7,t7=ev(p6,a),ev(p6,b),ev(p7,a),ev(p7,b)
    D=(s7*t6-t7*s6)/(b-a)
    B=-s7*t7
    A=a*D-s6*t7
    assert D.leading_coefficient()==rat(-1)
    assert D.degrees()==(6,6,0)
    G=[rat(p7[j-1])*D if j else Z for j in range(9)]
    for j in range(8):G[j]=G[j]-rat(p7[j])*A
    for j in range(7):G[j]=G[j]+rat(p6[j])*B
    H,err=div_x(G,a)
    assert err==0
    H,err=div_x(H,b)
    assert err==0
    J,HH=div_x(H,c)

    left=sum((x*a**j*rat(Q(1,j+2)) for j,x in enumerate(J)),Z)
    from math import comb
    right=sum((x*sum((rat(Q(comb(j,k),(k+1)*(k+2)))*b**(j-k)*(1-b)**k
                for k in range(j+1)),Z) for j,x in enumerate(J)),Z)
    assert HH.degrees()==(6,6,6)
    assert left.degrees()==(11,6,5)
    assert right.degrees()==(6,11,5)
    Ny=[K.constant(rat(-1)),O]
    Ma=integral(mul(H,[Z,O],Ny,[-b,O]))
    Mc=integral(mul(J,[Z,O],Ny,[-a,O],[-b,O]))
    L0=sum((x*a**j*rat(Q(1,j+3)) for j,x in enumerate(J)),Z)
    L1=sum((x*c**j*(c*rat(Q(1,j+3))-a*rat(Q(1,j+2))) for j,x in enumerate(J)),Z)
    mask=Mc*c*L1-Ma*a**2*L0
    assert mask.degrees()==(14,13,12)

    res=[]
    for x,y,d in ((HH,left,(60,30,0)),(HH,right,(30,60,0)),(left,right,(49,49,0))):
        value=x.resultant(y,2)
        quotient=value/(D**6)
        assert quotient*D**6==value and quotient.degrees()==d
        res.append(quotient)
    return D,HH,mask,res

rational_D,rational_H,rational_mask,rational=build(0)
D,H,mask,modular=build(PRIME)
def reduce(p):
    result={}
    for m,v in p.to_dict().items():
        v=Q(str(v))
        w=v.numerator*pow(v.denominator,-1,PRIME)%PRIME
        if w:result[m]=w
    return result
assert all(reduce(x)==y.to_dict() for x,y in zip([rational_D,rational_H,rational_mask,*rational],[D,H,mask,*modular]))
print("exact small c-resultant degrees:",[x.degrees() for x in rational],flush=True)

def unary(poly):
    d=poly.to_dict()
    assert all(j==k==0 for i,j,k in d)
    return nmod_poly([d.get((i,0,0),0) for i in range(poly.degrees()[0]+1)],PRIME)

R0,R1,R2=modular
S0=unary(R0.resultant(R1,1))
S1=unary(R0.resultant(R2,1))
M=H.resultant(mask,2)
assert M.degrees()==(156,150,0)
# This split is only a finite-field speed-up. In characteristic zero use M itself.
Mred=M/(D**13)
assert Mred*D**13==M and Mred.degrees()==(78,72,0)
SD=unary(R0.resultant(D,1))
SM=unary(R0.resultant(Mred,1))
S2=SM*SD**13
assert [S0.degree(),S1.degree(),SD.degree(),SM.degree(),S2.degree()]==[4500,4170,510,6630,13260]

def residue(v):
    return v.numerator*pow(v.denominator,-1,PRIME)%PRIME
P7=nmod_poly([residue(v) for v in p7],PRIME)
assert S0.gcd(S1).gcd(S2)==P7**120
print("modular b-resultant degrees:",[S0.degree(),S1.degree(),S2.degree()])
print("projected gcd is exactly p7^120, degree",120*P7.degree())
