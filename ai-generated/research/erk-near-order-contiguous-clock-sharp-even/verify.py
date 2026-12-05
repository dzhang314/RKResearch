#!/usr/bin/env python3
"""Exact checks of the contiguous-clock theorem and universal even sharpness."""
from itertools import product
from math import factorial,ceil
import sympy as S
Q=S.Rational

def zero(x):
    assert S.cancel(x)==0,x

def check_distance():
    a,b,c,d=S.symbols('a b c d')
    A=S.zeros(4)
    for i in range(4):
        for j in range(i):A[i,j]=S.Symbol(f'a{i+1}{j+1}')
    C=S.diag(a,b,c,d);I=S.eye(4)
    beta=S.Matrix(1,4,S.symbols('bb1:5'));e=S.Matrix(S.symbols('e1:5'))
    P=(beta*A**3*e)[0];qq=(beta*(C-a*I)*(C-b*I)*(C-d*I)*e)[0]
    J=(beta*A*(C-a*I)*(C-b*I)*e)[0];L=(beta*(C-d*I)*A**2*e)[0]
    zero(P*qq-J*L)
    p,i=S.symbols('p i')
    Q0=i*(i+1)*(i+2)-p*i*(i+1)*(a+b+d)+p*(p-1)*i*(a*b+a*d+b*d)-p*(p-1)*(p-2)*a*b*d
    J0=i*(i+1)-p*i*(a+b)+p*(p-1)*a*b
    L0=i+2-p*d
    zero(J0*L0-Q0+p*(d-1)*(2*(p-1)*a*b-i*(a+b)))
    # Verify targets directly by independent factorial integration, all windows p5..30.
    t=S.Symbol('t')
    for pp in range(5,31):
        for ii in range(2,pp-2):
            rr=pp-(ii+3)
            def integ(poly,d0):
                # t^(ii−1)/(ii−1)! multiplied by poly, d0 unary integrations,
                # followed by the effective beta integral.
                out=S.Integer(0)
                for (j,),co in S.Poly(poly,t).terms():
                    n=j+ii-1
                    v=Q(factorial(pp)*factorial(n),factorial(ii-1)*factorial(n+d0+rr+1))
                    out+=co*v
                return out
            # P=J^3 of the tall vector; Q=polynomial mask; J=one integration.
            assert integ(S.Integer(1),3)==1
            zero(integ((t-a)*(t-b)*(t-d),0)-Q0.subs({p:pp,i:ii}))
            zero(integ((t-a)*(t-b),1)-J0.subs({p:pp,i:ii}))
            # L: (t-d) multiplies the already integrated tall vector twice.
            v=Q(factorial(pp)*factorial(ii+2),factorial(ii+1)*factorial(pp))-d*Q(factorial(pp),factorial(pp-1))
            zero(v-L0.subs({p:pp,i:ii}))
    print("Four-stage single-path identity, target factorization and exact beta targets p5..30.")

def check_classification():
    for p in range(7,31):
        q=ceil((p-4)/2)
        def parity(n,first=False):
            out=[]
            for h in range(n+1):
                if not first or h>0:out.append('0'*h+'1'*(n-h))
            for h in range(n):
                if not first or h>0:out.append('0'*h+'a'+'1'*(n-h-1))
            return out
        counts=[];rem=set()
        for E,O in product(parity(p//2,True),parity((p-1)//2)):
            seq=['0']+[(E if i%2 else O)[(i-1)//2]for i in range(1,p)]
            n=seq.count('a')
            if n==0:continue
            # Impose all gap≥2 identities on limiting endpoint/nonendpoint labels.
            if any(seq[i]!='0'and seq[j]!='1'for i in range(p)for j in range(i+2,p)):continue
            if n==2:seq[[i for i,x in enumerate(seq)if x=='a'][1]]='b'
            regular={0}
            for i,x in enumerate(seq):
                if x=='0' and any(y!='1'for y in seq[i+2:]):regular.add(i)
                if x=='1' and any(y!='0'for y in seq[:max(0,i-1)]):regular.add(i)
            if any(x!='1'for x in seq[3:]):regular.add(1)
            r0=sum(seq[i]=='0'for i in regular);r1=sum(seq[i]=='1'for i in regular)
            if max(r0,r1)>=q+n+1:continue
            h=next(i for i,c in enumerate(seq)if c!='0');rh=sum(i in regular for i in range(h))
            if h>=3 and 1 in regular and rh>=q+1:continue
            if n==1 and min(r0,r1)-1>=q:continue
            rem.add(''.join(seq))
        m=p//2
        if p%2==0:
            want={'0'*(m-1)+'a'+'1'*m,'0'*(m-2)+'ab'+'1'*m}
        else:
            want={'0'*(m-1)+'a'+'1'*(m+1),'0'*m+'a'+'1'*m,
                  '0'*(m-1)+'a0'+'1'*m,'0'*(m-1)+'1a'+'1'*m,
                  '0'*(m-2)+'ab'+'1'*(m+1),'0'*(m-1)+'ab'+'1'*m}
            if p==7:want.discard('0'*(m-2)+'ab'+'1'*(m+1))
        assert rem==want,(p,rem,want)
        for s in sorted(rem):
            assert s[0:2]=='00'
        counts.append(len(rem))
    print("All p7..30 exact classifications: 5 at p7, 2 at every even p, 6 at every odd p≥9.")

def check_even_formulae():
    h,b=S.symbols('h b',positive=True)
    p=2*h+4;a=1-b
    prodab=(h+1)/(2*(2*h+3))
    zero((h+1)*(h+2)-p*(h+1)+p*(p-1)*prodab)
    compat=b*(h+2-p*b)-(1-b)*(h+1-p*a)
    zero(compat-(h+3-(2*h+5)*b))
    bb=(h+3)/(2*h+5)
    zero(bb**2-bb+prodab+(2*h*h+9*h+11)/(2*(2*h+3)*(2*h+5)**2))
    t=S.Symbol('t')
    for n in range(2,15):
        # Symmetric beta Gauss moments.
        rho=[Q(factorial(n+j)*factorial(n),factorial(2*n+j+1)) for j in range(4)]
        assert rho[1]/rho[0]==Q(1,2)
        assert rho[2]/rho[0]==Q(n+2,2*(2*n+3))
        assert rho[2]-rho[1]+Q(n+1,2*(2*n+3))*rho[0]==0
        assert rho[3]-rho[2]+Q(n+1,2*(2*n+3))*rho[1]==0
        aa,bb=S.symbols('aa bb')
        def mom(p,r,j):return Q(factorial(p)*factorial(j),factorial(j+p-r+1))
        pp=2*n+4;rr=n+3
        D0=(mom(pp,rr,n+2)-(aa+bb)*mom(pp,rr,n+1)+aa*bb*mom(pp,rr,n))/n
        zero(D0-factorial(n-1)*((n+1)*(n+2)-pp*(n+1)*(aa+bb)+pp*(pp-1)*aa*bb))
        zero((mom(pp,rr,n+2)-bb*mom(pp,rr,n+1))/(n+1)-factorial(n)*(n+2-pp*bb))
        zero(mom(pp,rr,n+2)/(n+2)-aa*mom(pp,rr,n+1)/(n+1)-factorial(n)*(n+1-pp*aa))
        pp=2*n+2;rr=n+2
        I0=mom(pp,rr,n);I1=mom(pp,rr,n+1)
        assert I0==pp*factorial(n);assert I1==factorial(n+1)
        assert I1-Q(1,2)*I0==0
        assert I1/(n+1)==factorial(n)
    print("General even Gauss incompatibility and all exact isolated moment limits verified.")

def check_input_support():
    # These checks use independent symbolic clocks and A entries; no distinctness assumptions.
    for h in range(2,9):
        for e in (1,2):
            r=h+1+e
            c=S.Matrix([0,*S.symbols(f'c2:{r+1}')]);C=S.diag(*c);I=S.eye(r)
            A=S.zeros(r)
            for i in range(r):
                for j in range(i):A[i,j]=S.Symbol(f'a{i+1}_{j+1}')
            beta=S.Matrix(1,r,S.symbols(f'b1:{r+1}'))
            def P(k):
                z=S.ones(r,1)
                for j in range(k):z=(C-c[j]*I)*z
                return z
            if e==2:
                # prefix h zeros, two nonendpoints, one tail w.
                a,b,w=c[-3:]
                F=P(h-1);H=P(h)
                for Q0,U0 in [(A*F,(C-a*I)*(C-b*I)),(A*H,C-b*I),(A*(C-a*I)*H,I)]:
                    v=U0*Q0
                    assert all(S.expand(x)==0 for x in v[:-1])
                    zero((beta*v)[0]-beta[-1]*v[-1])
                Lh=beta[-1]*A[-1,h-1]*F[h-1]
                La=beta[-1]*A[-1,h]*F[h];Lb=beta[-1]*A[-1,h+1]*F[h+1]
                zero(beta[-1]*(A*F)[-1]-Lh-La-Lb)
                zero(beta[-1]*(A*H)[-1]-(a-c[h-1])*La-(b-c[h-1])*Lb)
                zero(beta[-1]*(A*(C-a*I)*H)[-1]-(b-a)*(b-c[h-1])*Lb)
            else:
                u,v,a,w=c[-4:];F=P(h-2);G=P(h-1);J=P(h)
                for Q0,U0 in [(A*F,(C-v*I)*(C-a*I)),(A*G,C-a*I),(A*J,I)]:
                    V=U0*Q0;assert all(S.expand(x)==0 for x in V[:-1])
                    zero((beta*V)[0]-beta[-1]*V[-1])
                Lu=beta[-1]*A[-1,h-2]*F[h-2];Lv=beta[-1]*A[-1,h-1]*F[h-1];La=beta[-1]*A[-1,h]*F[h]
                zero(beta[-1]*(A*F)[-1]-Lu-Lv-La)
                zero(beta[-1]*(A*G)[-1]-(v-u)*Lv-(a-u)*La)
                zero(beta[-1]*(A*J)[-1]-(a-u)*(a-v)*La)
    # Ordinary mask difference is a simple polynomial subtraction, independent of h.
    t,w,x=S.symbols('t w x')
    zero((t-x)-(t-w)-(w-x))
    print("Symbolic shifted input-mask support and all isolated expansions h2..8.")

if __name__=='__main__':
    check_distance();check_classification();check_even_formulae();check_input_support()
