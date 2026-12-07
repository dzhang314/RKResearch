#!/usr/bin/env python3
"""Exact residual Gram SDP coefficient and example replay."""
import sympy as S
from itertools import combinations
Q=S.Rational; M=S.Matrix
def ck(a,b=0):assert S.simplify(a-b)==0,(a,b)
def mc(A,B):
    assert A.shape==B.shape
    for a,b in zip(A,B):ck(a,b)
def pd(A):
    return all(S.simplify(A[:i,:i].det())>0 for i in range(1,A.rows+1))
def psd(A):
    n=A.rows
    return all(S.simplify(A.extract(K,K).det())>=0 for j in range(1,n+1)
               for K in combinations(range(n),j))

def main():
    # Check the linear functional coefficients and exact dual blocks.
    s=3;A=M(s,s,lambda i,j:Q((i+2)*(j+1)-4,7))
    b=M([Q(1,6),Q(1,3),Q(1,2)])
    g=M(S.symbols("g:3"));mu=M(S.symbols("m:3"));eta=S.Symbol("eta")
    C=[]
    for i in range(s):
        K=S.zeros(2*s);K[i,s+i]=K[s+i,i]=Q(1,2)
        for j in range(s):
            K[s+j,s+i]-=A[i,j]/2
            K[s+i,s+j]-=A[i,j]/2
        C.append(K)
    D=S.diag(*g);H=(D*A+A.T*D)/2;B=S.diag(*b)
    R=S.diag(*list(b),*[0]*s);v=mu.col_join(-b)
    Z=eta*R-v*v.T
    for i in range(s):Z-=g[i]*C[i]
    U=(eta*B-mu*mu.T).row_join(mu*b.T-D/2).col_join(
        (b*mu.T-D/2).row_join(H-b*b.T))
    mc(Z,U)
    # Gram inner products match residual vector definition.
    r=M(5,s,lambda i,j:Q((i+1)*(j+2)%7-3,4))
    z=M(5,s,lambda i,j:Q((i+2)*(j+1)%5-2,3))
    G=r.row_join(z).T*r.row_join(z)
    e=r-z*A.T
    for i in range(s):ck(S.trace(C[i]*G),(e[:,i].T*z[:,i])[0])
    print('Gram linear coefficient and dual block identities PASS')

    # Algebraically stable invertible 3-stage exact order2 witness.
    A=S.ones(3)/6+M([[0,0,1],[0,0,2],[-1,-2,0]])
    b=S.ones(3,1)/3;B=S.diag(*b)
    mc(B*A+A.T*B-b*b.T,S.zeros(3));ck(A.det(),Q(1,6))
    c=A*S.ones(3,1);mc(c,M([Q(3,2),Q(5,2),-Q(5,2)]))
    ck(sum(b),1);ck((b.T*c)[0],Q(1,2))
    assert (b.T*c.multiply_elementwise(c))[0]!=Q(1,3)
    assert A[:2,:2].det()==0
    for k in range(1,4):
        for K in combinations(range(3),k):
            T=A.extract(K,K);assert T.det()>=0
            if T.det()==0:mc(b.extract(K,[0]).T*T.adjugate(),S.zeros(1,k))
    ep=S.Symbol('e',positive=True)
    G=M([[1,1],[1,1+ep*ep]])
    beta=(ep**4*S.eye(2)+G/6).inv()*M([1,-1])
    ck(S.limit(ep*ep*beta[1],ep,0,dir='+'),-12)
    v1=M([1,0]);v2=M([1,ep]);zv=[beta[0]*v1,beta[1]*v2,M([0,0])]
    rv=[M([1,0]),M([-1,0]),M([0,0])]
    ev=[]
    for i in range(3):
        vv=rv[i]
        for j in range(3):vv=vv-A[i,j]*zv[j]
        ev.append(vv)
    for v,i in ((v1,0),(v2,1)):
        mc(ep**-4*v*v.T*ev[i],zv[i])
    out=-(zv[0]+zv[1])/3
    ck(S.limit(ep*out[1],ep,0,dir='+'),4)
    print('invertible algebraically stable order2 witness, vector blowup 4/e PASS')

    # Radau2 strict separation and rational upper certificate.
    A=M([[Q(5,12),-Q(1,12)],[Q(3,4),Q(1,4)]])
    b=M([Q(3,4),Q(1,4)]);B=S.diag(*b)
    mu=M([[Q(9,10),Q(1,2)]])
    v=[M([1,0]),M([Q(3,5),Q(4,5)])]
    K=M(2,2,lambda i,j:A[i,j]*(v[i].T*v[j])[0])
    U=M.hstack(*[b[i]*v[i] for i in range(2)])
    L=S.zeros(2,4)
    for i in range(2):L[i,2*i:2*i+2]=v[i].T
    C=S.kronecker_product(mu,S.eye(2))-U*K.inv()*L
    mc(K,M([[Q(5,12),-Q(1,20)],[Q(9,20),Q(1,4)]]))
    mc(C[1,:],M([[Q(27,38),Q(9,10),-Q(15,38),-Q(1,38)]]))
    Bi=S.kronecker_product(B.inv(),S.eye(2))
    L2=(C*Bi*C.T)[1,1];a2=Q(52,25)
    ck(L2,Q(21472,9025));assert L2>a2
    lower=a2+(L2-a2)**2/(4*L2)
    ck(lower,Q(101223721,48446200))
    # Finite positive maps already separate, not just the limiting rows.
    D=S.diag(100*v[0]*v[0].T,100*v[1]*v[1].T)
    F=S.kronecker_product(mu,S.eye(2))-S.kronecker_product(b.T,S.eye(2))*D*(S.eye(4)+S.kronecker_product(A,S.eye(2))*D).inv()
    assert (F*Bi*F.T)[1,1]>a2
    G0=S.diag(1,Q(9,50));H0=(G0*A+A.T*G0)/2
    assert pd(H0)
    t0=(b.T*H0.inv()*b)[0];ck(t0,Q(60000,26039))
    muc=G0*H0.inv()*b/2;mc(muc,M([Q(19650,26039),Q(10989,26039)]))
    eta=Q(21711,10000)
    gap=eta*B-t0*G0*H0.inv()*G0/4
    assert pd(gap)
    ck(gap.det(),Q(179340695815128597,28248337115710400000000))
    G=t0*G0;H=(G*A+A.T*G)/2
    Z=(eta*B-muc*muc.T).row_join(muc*b.T-G/2).col_join(
        (b*muc.T-G/2).row_join(H-b*b.T))
    assert psd(Z)
    print('RadauIIA2 exact vector optimum squared bounds',lower,eta,'PASS')

    # One-stage case matches the scalar formula exactly.
    aa,bb,gg=S.symbols("a b gamma",positive=True)
    H=gg*aa
    ck((bb*bb/H)*(gg*gg/(bb*H))/4,bb/(4*aa*aa))
    ck(gg*bb/(2*H),bb/(2*aa))
    print('one-stage exact minimax formula PASS')
    # Exact diagonal certificate on collocation polynomial coordinates.
    x=S.Symbol('x')
    for n in range(1,13):
        L=S.legendre(n,2*x-1)
        for fam in ('Gauss','right-Radau'):
            pi=S.Poly(L if fam=='Gauss' else L-S.legendre(n-1,2*x-1),x).monic()
            assert pi.eval(0)!=0
            J=M(n,n,lambda i,j:S.rem(S.Poly(x**(j+1),x),pi).nth(i)/(j+1))
            C=M(n,n,lambda i,j:S.rem(S.Poly(x**(j+1),x),pi).nth(i))
            H=M(n,n,lambda i,j:Q(1,i+j+1))
            Gam=H*C.inv()
            assert Gam==Gam.T and pd(Gam)
            K=(Gam*J+J.T*Gam)/2
            D=S.diag(*[Q(1,j+1) for j in range(n)])
            mc(K,D*(S.ones(n)+H)*D/2)
            assert pd(K)
            b=M([Q(1,j+1) for j in range(n)])
            ck((b.T*K.inv()*b)[0],Q(2*n*n,1+n*n))
    print('strict Gauss/right-Radau diagonal stability certificate s=1..12 PASS')

    # Lobatto singular witnesses and neighbouring exact rational diagonal
    # certificates, in the same polynomial coefficient coordinates.
    mx_halves=0;nc=0
    for N in range(2,13):
        L=lambda j:S.legendre(j,2*x-1)
        pi=S.Poly(x*(x-1)*S.diff(L(N),x),x)
        ck(pi.diff().as_expr(),N*(N+1)*L(N))
        P=S.Poly(S.diff(L(N),x),x).monic()
        mc(M([pi.gcd(pi.diff().diff()).monic().as_expr()]),M([P.as_expr()]))
        aa=S.Symbol('aa')
        # Synthetic quotient F for a formal root a, and F'(a)=pi''(a)/2.
        pmon=pi.monic()
        F=S.div(S.Poly(pmon.as_expr(),x,domain=S.QQ[aa]),S.Poly(x-aa,x,domain=S.QQ[aa]))[0]
        ck(F.diff().as_expr().subs(x,aa),pmon.diff().diff().as_expr().subs(x,aa)/2)
        # At an interior root, the two endpoint quotient values vanish.
        pa=S.Poly(P.as_expr().subs(x,aa),aa)
        for x0 in (0,1):
            assert S.rem(S.Poly(F.eval(x0),aa),pa).is_zero
        assert S.rem(S.Poly(F.diff().as_expr().subs(x,aa),aa),pa).is_zero
        n=N+1;CN=S.binomial(2*N,N)
        pi0=S.Poly((L(N+1)-L(N))/S.binomial(2*N+2,N+1),x)
        pi1=S.Poly((L(N)-L(N-1))/CN,x)
        lamL=Q(2*N+1,N)
        ck((pi0+Q(N+1,2*(2*N+1))*pi1).as_expr(),pmon.as_expr())
        for lam in (Q(1,8),Q(1),Q(2),lamL-Q(1,2**12)):
            tau=N*(lam-1)/(2*(2*N+1))
            nod=pi0+tau*pi1
            assert nod.eval(0)!=0
            a=S.zeros(n)
            for j in range(N):a[j+1,j]=Q(1,j+1)
            last=S.Poly((x**(N+1)-pi0.as_expr())/(N+1)+tau*pi1.as_expr()/N,x)
            a[:,N]=M([last.nth(j) for j in range(n)])
            Hil=M(n,n,lambda i,j:Q(1,i+j+1))
            H=Hil.copy();H[N,N]+=(lam-1)/(CN**2*(2*N+1))
            C=M(n,n,lambda i,j:S.rem(S.Poly(x**(j+1),x),nod).nth(i))
            Gam=H*C.inv()
            assert Gam==Gam.T and pd(Gam)
            H0=(H*a+a.T*H)/2;H1=(Gam*a+a.T*Gam)/2
            K=M(n,N-1,lambda i,j:int(i==j+1)-Q(int(i==0),j+2))
            mc(H0*K,S.zeros(n,N-1));assert H0.rank()==2
            LL=M(n,N-1,lambda i,j:Q(int(i==j+1)-int(i==0),j+2))
            mc(K.T*H1*K,LL.T*Hil*LL/2)
            assert pd(K.T*H1*K)
            # Explicit tiny positive rational perturbation, made smaller
            # if necessary (the mathematical proof ensures existence).
            eps=Q(1,2**(16*N+64));halves=0
            while not pd(H0+eps*H1):
                eps/=2;halves+=1;assert halves<100
            mx_halves=max(mx_halves,halves);nc+=1
    print('Lobatto singular root witnesses N=2..12, positive-clock rational diagonal certificates',nc,'extra halvings',mx_halves,'PASS')

    # Smallest L-stable Lobatto transition unbounded example, exact order4.
    a=M([[Q(1,6),-Q(1,3),Q(1,6)],[Q(1,6),Q(5,12),-Q(1,12)],[Q(1,6),Q(2,3),Q(1,6)]])
    b=M([Q(1,6),Q(2,3),Q(1,6)]);c=a*S.ones(3,1);C=S.diag(*c);B=S.diag(*b)
    mc(c,M([0,Q(1,2),1]));mc(a[2,:],b.T)
    assert psd(B*a+a.T*B-b*b.T) and a.det()!=0
    sqc=c.multiply_elementwise(c);cub=sqc.multiply_elementwise(c)
    for y,val in [(S.ones(3,1),1),(c,Q(1,2)),(sqc,Q(1,3)),(a*c,Q(1,6)),
                  (cub,Q(1,4)),(C*a*c,Q(1,8)),(a*sqc,Q(1,12)),(a*a*c,Q(1,24))]:
        ck((b.T*y)[0],val)
    assert (b.T*cub.multiply_elementwise(c))[0]!=Q(1,5)
    f=2*c-S.ones(3,1);mc(a*f,sqc-c);mc(f.multiply_elementwise(a*f),S.zeros(3,1))
    mc(a.extract([0,2],[0,2]),S.ones(2)/6)
    # Reuse exact rank-one stage map beta equations above; endpoint b=1/6.
    ck(S.limit(-ep*ep*beta[1]/6,ep,0,dir='+'),2)
    print('order4 Lobatto transition exact trees and 2/e vector blowup PASS')
    print('PASS')
if __name__=="__main__":main()
