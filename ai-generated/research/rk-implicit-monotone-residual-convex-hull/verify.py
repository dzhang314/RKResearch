#!/usr/bin/env python3
"""Exact coefficient/geometry replay for heterogeneous residual theorem."""
from itertools import product,combinations
import sympy as S
Q=S.Rational;M=S.Matrix
def ck(a,b=0):
    assert S.simplify(a-b)==0,(a,b)
def mc(A,B):
    assert A.shape==B.shape
    for a,b in zip(A,B):ck(a,b)
def psd(A):
    assert A==A.T or all(S.simplify(x)==0 for x in A-A.T)
    n=A.rows
    return all(S.simplify(A.extract(K,K).det())>=0 for j in range(1,n+1)
               for K in combinations(range(n),j))
def rows(A,b):
    s=A.rows;out=[]
    for k in range(s+1):
        for K in combinations(range(s),k):
            det=S.Integer(1);v=S.zeros(1,s)
            if K:
                C=A.extract(K,K);w=b.extract(K,[0]).T
                det=S.simplify(C.det());assert det>=0
                num=(w*C.adjugate()).applyfunc(S.simplify)
                if not det:mc(num,S.zeros(1,len(K)));continue
                for j,i in enumerate(K):v[i]=S.simplify(num[j]/det)
            out.append((K,det,v))
    return out
def actual(A,b,d):
    D=S.diag(*d);L=S.eye(A.rows)+A*D
    return S.simplify(L.det()),(-b.T*D*L.inv()).applyfunc(S.simplify)
def cvcheck(A,b,d,rr):
    delta,v=actual(A,b,d)
    D=S.Integer(0);N=S.zeros(1,A.rows)
    for K,m,u in rr:
        q=m*S.prod(d[i] for i in K)
        D+=q;N-=q*u
    ck(D,delta);mc(N,delta*v)
def n2(v,b):return S.simplify((v*S.diag(*[1/x for x in b])*v.T)[0])
def ball(A,b,center,R2,diam):
    rr=rows(A,b)
    for _,_,v in rr:assert S.simplify(R2-n2(v-center,b))>=0
    if diam is not None:ck(n2(diam[0]-diam[1],b),4*R2)
    return rr

def main():
    g=1-1/S.sqrt(2)
    small=[
        ("Euler",M([[1]]),M([1]),M([[Q(1,2)]]),Q(1,4),[M([[0]]),M([[1]])]),
        ("midpoint",M([[Q(1,2)]]),M([1]),M([[1]]),1,[M([[0]]),M([[2]])]),
        ("RadauIIA2",M([[Q(5,12),-Q(1,12)],[Q(3,4),Q(1,4)]]),M([Q(3,4),Q(1,4)]),
            M([[Q(9,10),Q(1,2)]]),Q(52,25),[M([[Q(9,5),0]]),M([[0,1]])]),
        ("Gauss2",M([[Q(1,4),Q(1,4)-S.sqrt(3)/6],[Q(1,4)+S.sqrt(3)/6,Q(1,4)]]),M([Q(1,2)]*2),
            M([[(2-S.sqrt(3))/2,S.sqrt(3)/2]]),5+2*S.sqrt(3),[M([[2,0]]),M([[-S.sqrt(3),S.sqrt(3)]])]),
        ("LobattoIIIC2",M([[Q(1,2),-Q(1,2)],[Q(1,2),Q(1,2)]]),M([Q(1,2)]*2),
            M([[Q(1,2),Q(1,2)]]),1,[M([[1,0]]),M([[0,1]])]),
        ("SDIRK2",M([[g,0],[1-g,g]]),M([1-g,g]),
            M([[(1+S.sqrt(2))/2,Q(1,2)]]),Q(3,2)+S.sqrt(2),[M([[1+S.sqrt(2),0]]),M([[0,1]])]),
    ]
    count=0;symbolic=0
    for name,A,b,c,R2,diam in small:
        B=S.diag(*b)
        assert psd(B*A+A.T*B)
        if name!="SDIRK2":assert psd(B*A+A.T*B-b*b.T)
        rr=ball(A,b,c,R2,diam)
        s=A.rows;d=S.symbols('d:'+str(s),nonnegative=True);D=S.diag(*d)
        det=(S.eye(s)+A*D).det();num=-b.T*D*(S.eye(s)+A*D).adjugate()
        d0=sum(m*S.prod(d[i] for i in K) for K,m,u in rr)
        n0=S.zeros(1,s)
        for K,m,u in rr:n0-=m*S.prod(d[i] for i in K)*u
        ck(det,d0);mc(num,n0);symbolic+=1
        for ds in product([Q(0),Q(1,3),Q(4)],repeat=s):
            cvcheck(A,b,ds,rr);count+=1
        print(name,'heterogeneous radius squared',R2)

    # Algebraically stable rational matrices built from BB^T-like
    # positive semidefinite forms plus skew, and exact clone singular blocks.
    for s in range(2,7):
        b=M([Q(i+1,s*(s+1)//2) for i in range(s)]);B=S.diag(*b)
        G=M(s,2,lambda i,j:Q(((i+1)*(j+2)+1)%7-3,3))
        K=M(s,s,lambda i,j: Q((i-j)*(i+j+1),s*s+1))
        A=B.inv()*((b*b.T+G*G.T)/2+K)
        mc(B*A+A.T*B-b*b.T,G*G.T)
        rr=rows(A,b)
        for d in product([Q(0),Q(1)],repeat=s):
            cvcheck(A,b,d,rr);count+=1
        for l in range(8):
            d=[Q((i+1)*(l+2)%11,1+i%3) for i in range(s)]
            cvcheck(A,b,d,rr);count+=1
    for s in range(2,9):
        b=S.ones(s,1)/s;A=S.ones(s,1)*b.T/2;B=S.diag(*b)
        mc(B*A+A.T*B-b*b.T,S.zeros(s))
        rr=rows(A,b);assert len(rr)==s+1
        center=2*S.ones(1,s)/s;R2=4*(s-1)
        for _,_,v in rr:assert n2(v-center,b)<=R2
        # Average of the s nonzero vertices forces this radius.
        ck(sum(n2(v-center,b) for K,m,v in rr if K)/s,R2)
        for l in range(5):
            d=[Q((i+1)*(l+2)%9,1+i%2) for i in range(s)]
            cvcheck(A,b,d,rr);count+=1
    d=S.Symbol('d',nonnegative=True)
    A=M([[0,1],[-1,0]]);b=M([Q(1,2)]*2)
    ck(A.det(),1)
    mc(actual(A,b,[d,0])[1],M([[-d/2,0]]))
    print('multi-affine instances',count,'symbolic small tables',symbolic,'clone sizes 2..8, singular blowup PASS')

    # Order-two closed family, entirely symbolic positive lambda.
    l=S.Symbol('lambda',positive=True)
    A=M([[(l*l+9)/(6*(l+3)),-l*l/(3*(l+3))],[3/(l+3),l/(l+3)]])
    b=M([3/(l+3),l/(l+3)]);B=S.diag(*b)
    c=M([(3-l)/6,1])
    mc(A*S.ones(2,1),c);ck(sum(b),1);ck((b.T*c)[0],Q(1,2))
    mc(b.T*A,b.T*(S.eye(2)-S.diag(*c)))
    mc(b.T*A.inv(),M([[0,1]]))
    rstar=3*(b.T*c.multiply_elementwise(c))[0]-1
    tall=6*(b.T*A*c)[0]-1
    ck(rstar,(l-1)/4);ck(tall,-2*rstar)
    u=18/(l*l+9)
    ck(b[0]/A[0,0],u)
    R2=(u*u/b[0]+1/b[1])/4
    ck(R2,(l+3)*(108/(l*l+9)**2+1/l)/4)
    ck(4*S.diff(R2,l)*l*l*(l*l+9)**3,
       -3*(l**6+135*l**4+432*l**3-81*l*l+729))
    assert 81**2-4*135*729<0
    print('symbolic order2 radius/strict derivative PASS')

    # Exact common-generator dissipative operator bounds. Non-normal
    # matrices are included via skew minus a positive rank-two form.
    euler=small[0];rada=small[2]
    common=[(euler[1],euler[2],M([[Q(1,2)]]),Q(1,4)),
            (rada[1],rada[2],M([[Q(3,4),Q(1,2)]]),Q(7,4))]
    nchecks=0
    for A,b,mu,R2 in common:
        s=A.rows;Bi=S.diag(*[1/x for x in b])
        for n in range(1,5):
            for seed in range(1,7):
                K=M(n,n,lambda i,j:Q((i-j)*(i+j+seed),seed))
                V=M(n,2,lambda i,j:Q(((i+1)*(j+2)*seed+3)%11-5,3))
                J=K-V*V.T
                assert J+J.T==-2*V*V.T
                Z=S.eye(s*n)-S.kronecker_product(A,J)
                row=S.kronecker_product(b.T,J)*Z.inv()+S.kronecker_product(mu,S.eye(n))
                G=row*S.kronecker_product(Bi,S.eye(n))*row.T
                assert psd(R2*S.eye(n)-G)
                nchecks+=1
    A,b,mu,R2=common[1];J=M([[0,-S.sqrt(6)],[S.sqrt(6),0]])
    Z=S.eye(4)-S.kronecker_product(A,J)
    row=(S.kronecker_product(b.T,J)*Z.inv()+S.kronecker_product(mu,S.eye(2))).applyfunc(S.simplify)
    G=row*S.kronecker_product(S.diag(*[1/x for x in b]),S.eye(2))*row.T
    mc(G,R2*S.eye(2))
    m=S.Symbol('M',real=True);J=M([[-1,m],[0,-1]])
    mc(J*(S.eye(2)-J).inv()+S.eye(2)/2,M([[0,m/4],[0,0]]))
    print('common dissipative exact block inequalities',nchecks,'rotation equality/Jordan blowup PASS')
    print('PASS')
if __name__=='__main__':main()
