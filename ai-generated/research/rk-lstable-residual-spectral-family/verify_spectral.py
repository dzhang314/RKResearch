#!/usr/bin/env python3
"""Exact replay of the Padé/residual family and signed quasi-Radau branch."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"rk-lstable-residual-principal-pareto"))
from verify import S,Q,M,t,orth,int_poly,qrule,complete,check,matcheck,check_trees
z=S.Symbol('z')

def pade(m,n):
    def num(m,n,z):
        return sum(S.factorial(m+n-j)*S.factorial(m)/
                   (S.factorial(m+n)*S.factorial(m-j)*S.factorial(j))*z**j
                   for j in range(m+1))
    return S.Poly(num(m,n,z),z),S.Poly(num(n,m,-z),z)

def verify_pade(m,n):
    p,q=pade(m,n)
    for k in range(m+n+2):
        v=sum(q.nth(j)/S.factorial(k-j) for j in range(min(k,n)+1))
        if k<=m+n:check(v,p.nth(k))
        else:check(S.factorial(k)*(p.nth(k)-v),(-1)**(n+1)/S.binomial(m+n,m))

def main():
    tables=paid=principal=0
    for N in range(1,13):
        C=S.binomial(2*N,N)
        J=int_poly((1-t)*orth(N-1).as_expr()**2)
        Pd,Qd=pade(N,N);Pr,Qr=pade(N,N+1)
        Pl,Ql=pade(N-1,N+1);Ps,Qs=pade(N-1,N)
        for m,n in ((N,N),(N,N+1),(N-1,N+1),(N-1,N)):verify_pade(m,n)
        lamL=Q(2*N+1,N)
        check((((1-lamL)*Pd+lamL*Pr)*Ql-((1-lamL)*Qd+lamL*Qr)*Pl).as_expr())
        check(((Pr-Pd)*Qs-(Qr-Qd)*Ps).as_expr())
        check((Qr-Qd).nth(1),Q(1,2)-Q(N+1,2*N+1))
        for lam in (Q(1,64),Q(1,2),Q(1),Q(2),lamL,Q(2**20)):
            tau=(lam-1)/(C*C*(2*N+1)*J)
            node=orth(N)+tau*orth(N-1)
            pi=S.Poly((t-1)*node.as_expr(),t)
            m=qrule(pi);s=N+1
            for j in range(2*N):check(m(j),Q(1,j+1))
            check(m(2*N)-Q(1,2*N+1),(lam-1)/(C*C*(2*N+1)))
            H=M(s,s,lambda i,j:m(i+j))
            assert all(H[:i,:i].det()>0 for i in range(1,s+1))
            T=M(s,s,lambda i,j:S.rem(S.Poly(t**(j+1),t),pi).nth(i))
            matcheck(H*T,T.T*H)
            e0=M([1]+[0]*N)
            for j in range(s):matcheck(T**j*e0,S.eye(s)[:,j])
            check(T.charpoly(t).as_expr(),pi.as_expr())
            assert pi.gcd(pi.diff()).degree()==0
            if lam<lamL:
                assert node.count_roots(0,1)==N
            elif lam==lamL:
                check(node.eval(0))
                R=S.div(node,S.Poly(t,t))[0]
                if N>1:assert R.count_roots(0,1)==N-1
            else:
                assert node.count_roots(-S.oo,0)==1
                if N>1:assert node.count_roots(0,1)==N-1
            bs=int_poly(node)/node.eval(1)
            A,b,H,rstar,tall,norm2,_=complete(N,pi,m,bs)
            check(rstar,(lam-1)/C**2);check(tall,(-1)**N*(lam-1)/C)
            check(norm2,N*N+Q(2*N+1)/lam)
            pp=(1-lam)*Pd+lam*Pr;qq=(1-lam)*Qd+lam*Qr
            r=[S.Integer(1)];v=e0
            for k in range(1,2*N+3):
                r.append((b*v)[0]);v=A*v
            # Exact scalar stability series test with the actual stage matrix.
            for k in range(2*N+3):
                check(sum(qq.nth(j)*r[k-j] for j in range(min(k,N+1)+1)),pp.nth(k))
            if lam==1:
                check(S.factorial(2*N+2)*r[2*N+2]-1,(-1)**(N+2)/S.binomial(2*N+1,N))
            if N<=4 and lam in (Q(1,2),Q(1),Q(2)):
                u,v=check_trees(pi,A,b,2*N,abs(lam-1)/C)
                paid+=u;principal+=v
            tables+=1
        print('N',N,'six signed parameters, positive Gram and Padé limits PASS',flush=True)
    print('tableaux',tables,'paid tree checks',paid,'principal checks',principal)
    print('PASS')
if __name__=='__main__':main()
