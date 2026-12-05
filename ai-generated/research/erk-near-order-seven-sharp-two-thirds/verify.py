#!/usr/bin/env python3
"""Exact symbolic/rational replay for the seven-stage sharp two-thirds proof."""
from itertools import product
from math import factorial
from random import Random
import sympy as S
Q=S.Rational

def zero(expr):
    assert S.cancel(expr)==0, expr

def dot(row, col):
    return (row*col)[0]

def check_support():
    # Clock coordinates independent, so these checks need no row-sum assumptions.
    u,v,k,w,x,y=S.symbols("u v k w x y")
    c=S.Matrix([0,u,v,k,w,x,y])
    C=S.diag(*c); I=S.eye(7); one=S.ones(7,1)
    A=S.zeros(7)
    for i in range(7):
        for j in range(i):
            A[i,j]=S.Symbol(f"a{i+1}{j+1}")
    beta=S.Matrix(1,7,[*S.symbols('b1:6'),0,0]);bp=S.Matrix(1,7,[*S.symbols('p1:6'),0,0])
    d=A*c;g=A*C*c;D=d[2];E=d[3];z=A[3,2];B=beta[4]*A[4,3]
    chi=dot(beta,A*A*d);mu=dot(beta,A*d)
    zero(chi-B*z*D)
    zero((dot(beta,A*A*C*c)-u*mu)*D-chi*v*(v-u))
    zero(dot(beta,A*C*(C-u*I)*(C-v*I)*one)-B*k*(k-u)*(k-v))
    zero(dot(beta,A*(C-v*I)*d)-B*E*(k-v))
    zero(dot(beta,C*A*d)-w*mu-(k-w)*beta[3]*z*D)
    zero(dot(beta,C*(C-u*I)*(C-v*I)*(C-k*I)*one)-beta[4]*w*(w-u)*(w-v)*(w-k))
    zero(dot(beta,(C-v*I)*(C-k*I)*d)-beta[4]*d[4]*(w-v)*(w-k))
    f=C*(C-u*I)*(C-v*I)*one
    zero(chi*dot(bp,A*f)-dot(bp,A*A*d)*dot(beta,A*f))
    zero(beta[4]*d[4]-beta[4]*A[4,1]*u-beta[4]*A[4,2]*v-B*k)
    zero(beta[4]*g[4]-v*beta[4]*d[4]-B*k*(k-v)-beta[4]*A[4,1]*u*(u-v))
    zero(dot(beta,(C-k*I)*g)-beta[4]*(w-k)*g[4]-beta[2]*(v-k)*g[2])
    zero(g[2]-u*D)
    zero(dot(beta,C*(C-u*I)*(C-k*I)*(C-w*I)*one)-beta[2]*v*(v-u)*(v-k)*(v-w))
    gam=S.Matrix(1,7,[*S.symbols('q1:5'),0,0,0])
    e2=I[:,1]
    zero(u*(u-v)*dot(gam,A*e2)-dot(gam,A*C*(C-v*I)*one))
    zero(u*(v-k)*gam[2]*A[2,1]-dot(gam,(C-k*I)*A*c))
    bb=S.Matrix(1,7,S.symbols('w1:8'))
    F=C*(C-u*I)*(C-v*I)*(C-k*I)*one
    N5=bb[4]*F[4]*(w-x)*(w-y);N6=bb[5]*F[5]*(x-w)*(x-y)
    zero(N5-dot(bb,(C-x*I)*(C-y*I)*F))
    zero(N6-dot(bb,(C-w*I)*(C-y*I)*F))
    zero(N5-N6-(w-x)*dot(bb,(C-y*I)*F))
    print("Triangular support identities, reversed Newton masks, and N5−N6: exact.")

def check_moments():
    t,u,v,k=S.symbols('t u v k')
    integrate=lambda f:S.integrate(S.expand(f),(t,0,1))
    eff=lambda f:2520*integrate((1-t)**2*f)
    assert [eff(t**j) for j in range(1,5)]==[210,84,42,24]
    assert [eff(t**j*t*t/2) for j in range(3)]==[42,21,12]
    assert [eff(t**j*t**3/3) for j in range(2)]==[14,8]
    assert [eff(t**3/6),eff(t**4/6),eff(t**4/24)]==[7,4,1]
    assert eff(t**4/8)==3
    J=t**4/4-(u+v)*t**3/3+u*v*t*t/2
    X=t**4/24
    T=eff(J)
    zero(T-(6-14*(u+v)+42*u*v))
    zero(2520*integrate((1-t)*(J-T*X))-7*(u+v-6*u*v))
    zero(2520*integrate(J-T*X)-42*(2*u+2*v-11*u*v))
    zero(integrate(t*t*(t-v)*(t-k)*(1-t)**2)-(14*v*k-7*(v+k)+4)/420)
    zero(integrate(t*t*(t-v)*(t-k)*(1-t))-(5*v*k-3*(v+k)+2)/60)
    assert integrate((t-1)**3*t**3/3)==-Q(1,420)
    assert integrate((t-1)**2*t**3/3)==Q(1,180)
    assert integrate((t**3/3)**2)==Q(1,63)
    assert integrate(t*t*(t-Q(3,7))*(1-t)**2)!=0
    # Critical endpoint means, and two moments rule out a nontrivial linear root.
    for n0 in range(1,7):
        n1=6-n0
        for j in (0,1):
            if (j==0 and n0==0) or (j==1 and n1==0):continue
            a=n0-1+j;b=n1-j
            moments=[Q(factorial(a+i)*factorial(b),factorial(a+b+i+1))for i in range(3)]
            assert moments[1]/moments[0]==Q(n0+j,7)
            assert moments[0]*moments[2]>moments[1]**2
    F=14*v*k-7*(v+k)+4
    G=(6-14*v)*(1-k)-k*(8-14*k)
    J=5*v*k-3*(v+k)+2
    cub=14*k**3-14*k*k+2*k+1
    quad=-7*k*k+8*k-2
    zero(S.resultant(F,G,v)-14*cub)
    zero(S.resultant(F,J,v)-quad)
    assert S.resultant(cub,quad,k)==-119
    assert [F.subs({v:Q(3,7)}).expand(),F.subs({k:Q(4,7)}).expand()]==[1-k,v]
    assert (6-14*Q(1)) / Q(3,7)==-Q(56,3)
    assert (8-14*Q(3,7))/(1-Q(3,7))==Q(7,2)
    assert 6-14*Q(4,7)==-2
    print("All target moments, polynomial comparison, beta means, and resultant −119: exact.")

def check_parities():
    # Generate parity chains with endpoint transitions or a unique exception.
    E=[];O=[]
    for n0 in range(4):
        O.append(tuple('0'*n0+'1'*(3-n0)))
        if n0>0:E.append(tuple('0'*n0+'1'*(3-n0)))
    for n0 in range(3):
        O.append(tuple('0'*n0+'a'+'1'*(2-n0)))
        if n0>0:E.append(tuple('0'*n0+'a'+'1'*(2-n0)))
    def mark(seq):
        if 'a'in seq:return set(),0
        n0=seq.count('0')
        if n0==0:return {0},0
        if n0==3:return {2},0
        return {n0-1,n0},1
    groups={0:{},1:{},2:{}}
    for even,odd in product(E,O):
        ns=('0',even[0],odd[0],even[1],odd[1],even[2],odd[2])
        cnt=ns.count('a')
        em,ep=mark(even);om,op=mark(odd)
        slow={1+2*i for i in em}|{2+2*i for i in om}
        r0=sum(c=='0' and i not in slow for i,c in enumerate(ns))
        r1=sum(c=='1' and i not in slow for i,c in enumerate(ns))
        if cnt==0:
            assert r0+r1==5-ep-op and r0>=1
            if r1==0:assert r0>=3
            else: assert r0+r1-2+ep+op==3
        # If not all c4..c7 are one, the second clock is regular by the tail lemma.
        if ns[3:]!=('1',)*4:slow.discard(1)
        ns=list(ns)
        if cnt==2:ns[[i for i,c in enumerate(ns)if c=='a'][1]]='b'
        label=''.join(ns)
        regular={i+1 for i,c in enumerate(ns)if c in('0','1') and i not in slow}
        groups[cnt][label]=regular
    assert list(map(len,groups.values()))==[12,17,6]
    one=groups[1];two=groups[2]
    simple='0000a01 000000a 000001a 000101a 000a010 00000a0 00000a1'.split()
    assert all(sum(s[i-1]=='0'for i in one[s])>=4 for s in simple)
    first_three='0001a11 000a011'.split()
    assert all(s.startswith('000') and s[3]!='0' and {1,2,3}<=one[s] for s in first_three)
    assert {1,2,3}<=one['0000a11']
    assert {1,2,4}<=one['00a0101'] and {1,2,4}<=one['00001a1']
    expected=set(simple+first_three+'0000a11 00a0101 00001a1 00a0111 000a111 001a111 00101a1 00a1111'.split())
    assert set(one)==expected
    assert one['00a0111']=={1,2,5,7}
    assert one['000a111']=={1,2,6,7}
    assert one['001a111']=={1,2,5,6,7}
    assert one['00101a1']=={1,2,4,5,7}
    assert one['00a1111']=={1,5,6,7}
    assert set(two)==set('000ab11 000a01b 0000ab1 00a01b1 00000ab 00ab111'.split())
    assert all(all(c in('a','b')or i+1 in reg for i,c in enumerate(s)) for s,reg in two.items())
    print("Parity enumeration: 12 endpoint-only, 17 one-exception, 6 two-exception geometries; all regularity flags exact.")

def check_hankel():
    # Limit matrix adjugate is supported only at its bottom-right, for either tail size.
    rng=Random(2718)
    for n in (3,4):
        m=list(S.symbols(f'm0:{n-1}'))+[S.Integer(0)]*n
        H=S.Matrix(n,n,lambda i,j:m[i+j])
        assert H.det()==0
        adj=H.adjugate()
        target=S.zeros(n);target[-1,-1]=(-1)**((n-1)*(n-2)//2)*m[n-2]**(n-1)
        assert adj==target
        # Exact identity checked at rational values, including dependent Vandermondes and zero weights.
        for rep in range(24):
            rr=[Q(rng.randrange(-8,9),rng.randrange(1,6))for _ in range(n)]
            b=[Q(rng.randrange(-8,9),rng.randrange(1,6))for _ in range(n)]
            g=[Q(rng.randrange(-8,9),rng.randrange(1,6))for _ in range(n)]
            if rep%3==0:rr[1]=rr[0]
            if rep%4==0:b[-1]=0
            mom=[sum(b[i]*rr[i]**j for i in range(n))for j in range(2*n-1)]
            H=S.Matrix(n,n,lambda i,j:mom[i+j])
            h=S.Matrix([sum(b[i]*g[i]*rr[i]**j for i in range(n))for j in range(n)])
            qq=sum(b[i]*g[i]**2 for i in range(n))
            zero(dot(h.T,H.adjugate()*h)-H.det()*qq)
    print("Tail Hankel limit adjugates symbolically exact; 48 exact rational full identities include repeated nodes, signed and zero weights.")

if __name__=='__main__':
    check_support();check_moments();check_parities();check_hankel()
