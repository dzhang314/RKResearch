"""Genuine shared ordinary fourth and quadratic reverse numerator at actual silent eighth."""
from flint import fmpq as Q, fmpq_mpoly_ctx,fmpq_mat
from itertools import combinations,product
from functools import lru_cache

C=fmpq_mpoly_ctx.get(('s0','t','u','gamma','eta','X'),ordering='lex')
s0,t,u,g,r,X=C.gens()
z=C.constant(0);one=C.constant(1)
TM=t*t-Q(1,2);UM=u**3-4*u*u-u+2
L3=(-Q(1,20),Q(3,5),-Q(3,2),1)
L4=(Q(1,70),-Q(2,7),Q(9,7),-2,1)
def coeff(A,i,j):
    return C.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in A.to_dict().items() if e[i]==j})
def plain(A):
    return (A%TM)%UM if not isinstance(A,(int,Q)) else C.constant(A)

class Model:
    def __init__(self,front):
        A,B,m=map(plain,(2+2*t,2-2*t,z) if front=='star' else (2+2*t,3+4*t,(1+6*t)/2))
        ha,hb=map(plain,((A-1)/2,(B-1-m)/2))
        self.Cub=plain(s0**3-3*(1+(A+B)/2)*s0**2+3*(A+B+A*B)*s0-3*A*B)
        self.front=front
        self.geometry=(A,B,m,ha,hb,g*A,g*B,g*s0,plain(1-g-g*u),1-g,plain(1+2*u-u*u))
    def red(self,A):return plain(A%self.Cub) if not isinstance(A,(int,Q)) else C.constant(A)
    def mul(self,A,B):return self.red(A*B)
    def ev(self,vals,x):
        w=z
        for a in reversed(vals):w=self.red(w*x+a)
        return w
    def at(self,A,i,x):
        return self.ev([coeff(A,i,k) for k in range(A.degrees()[i]+1)],x)
    def prod(self,vals):
        q=one
        for a in vals:q=self.mul(q,a)
        return q
    def inv(self,A):
        vals=A.to_dict()
        assert all(not any(e[3:]) for e in vals)
        ex=range(3) if A.degrees()[0]>0 else range(1)
        basis=list(product(ex,range(2),range(3),[0],[0],[0]))
        cols=[self.mul(A,C.from_dict({e:1})).to_dict() for e in basis]
        x=fmpq_mat([[a.get(e,0) for a in cols] for e in basis]).solve(
              fmpq_mat([[int(sum(e)==0)] for e in basis]))
        out=C.from_dict({e:x[i,0] for i,e in enumerate(basis) if x[i,0]})
        assert self.mul(out,A)==one
        return out
    def division(self,A,B,i):
        m=B.degrees()[i];inv=self.inv(coeff(B,i,m));v=C.gens()[i]
        out=z
        while A and A.degrees()[i]>=m:
            d=A.degrees()[i]-m
            w=self.mul(inv,coeff(A,i,m+d))*v**d
            out+=w
            A=self.red(A-w*B)
        return out,A
    def quo(self,A,B,i):
        out,rem=self.division(A,B,i)
        assert not rem and self.mul(out,B)==A
        return out
    def strip(self,A,factors,i=3):
        ex=[]
        for b in factors:
            j=0
            while A:
                q,r=self.division(A,b,i)
                if r:break
                assert self.mul(q,b)==A
                A=q;j+=1
            ex.append(j)
        return A,tuple(ex)

@lru_cache(None)
def setup(front):
    M=Model(front)
    red,prod,at,ev,quo=M.red,M.prod,M.at,M.ev,M.quo
    A,B,m,ha,hb,a,b,q,c,x,k=M.geometry
    L=ev(L4,X);L0=ev(L3,X)
    p4=at(L,5,q);p3=at(L0,5,q)
    Ld=quo(red(p4*L0-p3*L),X-q,5)
    S=red(p4*L+r*Ld)
    Sa,Sb,Sc,Sx=[at(S,5,w) for w in (a,b,c,x)]
    Delta=b-a
    F=red((b-X)*Sa*M.inv(ha)+(X-a)*Sb*M.inv(hb))
    Fa,Fb,Fc,Fx=[at(F,5,w) for w in (a,b,c,x)]
    assert Fa==red(Delta*Sa*M.inv(ha)) and Fb==red(Delta*Sb*M.inv(hb))
    T=red(2*Sc*Fx-k*Sx*Fc)
    E=(a,b,c,x)
    V=prod(E[j]-E[i] for i,j in combinations(range(4),2))
    vals=[
        -red(Sx*(a-q)*(Delta*M.inv(ha))**2*Sa*ev(L4,a)),
        -red(Sx*(b-q)*(Delta*M.inv(hb))**2*Sb*ev(L4,b)),
        -red((c-q)*2*M.inv(k)*Fc*Fx*ev(L4,c)),
        -red((x-q)*Fx*Fx*ev(L4,x))
    ]
    # At true T=0 all four values are -Sx*(clock-q)*F(clock)^2*L4(clock)/S(clock).
    R=z
    for i,e in enumerate(E):
        oth=[v for j,v in enumerate(E) if i!=j]
        D=prod(X-w for w in oth)
        w=(-1)**(3-i)*prod(oth[j]-oth[h] for h,j in combinations(range(3),2))
        assert red(w*at(D,5,e))==V
        R+=red(D*w*vals[i])
    R=red(R)
    DD=red(V*Sx*(X-q)*F*F*L+S*R)
    # The two terminal nodal values are only zero modulo the true T relation.
    reads=[at(DD,5,e) for e in E]
    assert reads[0]==reads[1]==reads[3]==0
    assert reads[2]==red(-V*(c-q)*Fc*ev(L4,c)*M.inv(k)*T)
    W0=red(k*Fx*at(DD.derivative(5),5,c)-2*Fc*at(DD.derivative(5),5,x))
    groups=(g,x-a,x-b,c-a,c-b,x-q,c-q,p4)
    W,ws=M.strip(W0,groups)
    H,hs=M.strip(T,groups)
    assert T.degrees()[3:]==(17,2,0) and W0.degrees()[3:]==(45,4,0)
    assert hs==(0,0,0,0,0,0,0,0) and ws==(1,1,1,0,0,0,0,0)
    assert H.degrees()[3:]==(17,2,0) and W.degrees()[3:]==(42,4,0)
    print(front,'shared fourth raw T,W',T.degrees()[3:],W0.degrees()[3:],
          'gamma guideds',hs,ws,'remaining',H.degrees()[3:],W.degrees()[3:],flush=True)
    return M,(H,W),(S,F,V,R,DD,Sx,p4,T),groups

if __name__=='__main__':
    for f in ('star','arithmetic'):setup(f)
