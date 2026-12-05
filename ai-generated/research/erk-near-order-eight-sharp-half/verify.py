#!/usr/bin/env python3
"""Independent exact checks for the sharp order-eight exponent proof."""
from collections import Counter
from itertools import product
from math import factorial,ceil
import sympy as S
Q=S.Rational

def zero(expr):
    assert S.cancel(expr)==0,expr

def parity_patterns(p):
    def chains(n,even):
        return [tuple('0'*l+'1'*(n-l)) for l in range(n+1) if not even or l>0]+[
                tuple('0'*l+'a'+'1'*(n-l-1)) for l in range(n) if not even or l>0]
    def mark(seq):
        if 'a'in seq:return set(),0
        l=seq.count('0');n=len(seq)
        if l==0:return {0},0
        if l==n:return {n-1},0
        return {l-1,l},1
    for E,O in product(chains(p//2,True),chains((p-1)//2,False)):
        ns=['0']+[(E if i%2 else O)[(i-1)//2] for i in range(1,p)]
        e=ns.count('a');em,ep=mark(E);om,op=mark(O)
        slow={1+2*i for i in em}|{2+2*i for i in om}
        r0=sum(s=='0'and i not in slow for i,s in enumerate(ns));r1=sum(s=='1'and i not in slow for i,s in enumerate(ns))
        assert r0+r1==p-2-ep-op
        if e==0:
            assert r0>=1
            if r1: assert r0+r1-2+ep+op==p-4
            else: assert r0-1>=ceil((p-4)/2)
        if not all(s=='1'for s in ns[3:]):slow.discard(1)
        if e==2:ns[[i for i,s in enumerate(ns)if s=='a'][1]]='b'
        yield ''.join(ns),e,slow

def classify(p):
    q=ceil((p-4)/2);counts=Counter();remain={}
    for ns,e,slow in parity_patterns(p):
        regzero={i+1 for i,s in enumerate(ns)if i not in slow and s=='0'}
        regone={i+1 for i,s in enumerate(ns)if i not in slow and s=='1'}
        r0=len(regzero);r1=len(regone)
        m=next((i for i,s in enumerate(ns)if s!='0'),p)
        rhead=sum(i not in slow for i in range(m))
        if e==0:reason='endpoint'
        elif max(r0,r1)>=q+e+1:reason='regular excess'
        elif m>=3 and rhead-1>=q and 2 in regzero:reason='prefix Newton'
        elif e==1 and min(r0,r1)-1>=q:reason='two critical means'
        else:
            reason='remaining';remain[ns]=(regzero,regone,{i+1 for i in slow})
        counts[reason]+=1
    return counts,remain

def check_parities():
    counts,remain=classify(8)
    assert counts=={'endpoint':16,'regular excess':19,'prefix Newton':7,
                    'two critical means':1,'remaining':6}
    want={
      '00a01111':({1,2},{5,7,8},{4,6}),
      '00a01011':({1,2,4},{5,7},{6,8}),
      '000a1111':({1,2},{6,7,8},{3,5}),
      '00ab1111':({1,2},{5,6,7,8},set()),
      '00a01b11':({1,2,4},{5,7,8},set()),
      '00a0101b':({1,2,4,6},{5,7},set())
    }
    assert remain==want
    for n in sorted(remain):print(n,*(sorted(g) for g in remain[n]))
    print("49 parity geometries: 16 endpoint, 19 regular-excess, 7 prefix-Newton, 1 incompatible means, 6 explicitly excluded.")

def check_moments():
    t,u,v,k=S.symbols('t u v k')
    J=t**4/4-(u+v)*t**3/3+u*v*t*t/2;X=t**4/24
    # General isolated-row comparison coefficient; verify via exact moments for p6..50.
    for p in range(6,51):
        r=p-5
        def m(deg,pow):
            return Q(factorial(p)*factorial(deg)*factorial(pow),
                     factorial(r)*factorial(deg+pow+1))
        def integ(f,pow):
            return sum(a*m(deg[0],pow) for deg,a in S.Poly(f,t).terms())
        T=6-2*p*(u+v)+p*(p-1)*u*v
        zero(integ(J,r)-T)
        assert integ(X,r)==1
        zero(integ(J-T*X,r-1)-Q(2*p,r)*(u+v-(p-1)*u*v))
    # The four base moment coefficients leading to the p8 masks.
    rho=lambda j:Q(factorial(8)*factorial(j),factorial(j+4))
    assert [rho(j)for j in range(1,5)]==[336,112,48,24]
    assert [rho(j+2)/2 for j in range(3)]==[56,24,12]
    assert [rho(j+3)/3 for j in range(2)]==[16,8]
    assert [rho(3)/6,rho(4)/8,rho(4)/24]==[8,3,1]
    for n0 in range(1,8):
        n1=7-n0
        for z in (0,1):
            if z==1 and n1==0:continue
            a=n0-1+z;b=n1-z
            T0=Q(factorial(a)*factorial(b),factorial(a+b+1))
            T1=Q(factorial(a+1)*factorial(b),factorial(a+b+2))
            assert T1/T0==Q(n0+z,8)
    # Two nonendpoint orthogonality, with no numerical roots.
    moments=[Q(factorial(j+2)*2,factorial(j+5)) for j in range(4)]
    assert [x/moments[0] for x in moments]==[1,Q(1,2),Q(2,7),Q(5,28)]
    sm,pr=S.symbols('sum prod')
    r0=moments[2]-sm*moments[1]+pr*moments[0]
    r1=moments[3]-sm*moments[2]+pr*moments[1]
    assert S.solve([r0,r1],(sm,pr))=={sm:1,pr:Q(3,14)}
    pol=t*t-t+Q(3,14)
    assert pol.subs(t,Q(3,8))!=0 and pol.subs(t,Q(5,9))==-Q(37,1134)
    zero(((6-16*v)*(1-k)-k*(8-16*k)).subs(v,1-k)-(18*k-10))
    assert 24-48*Q(1,2)==12-24*Q(1,2)==8-16*Q(1,2)==0
    assert 12-24+56*Q(3,14)==0
    print("Exact moment targets and general one-slow comparison coefficient p6..50; critical means and two-node orthogonality verified.")

def check_support():
    u,v,k,w,x,y,z=S.symbols('u v k w x y z')
    C=S.diag(0,u,v,k,w,x,y,z);I=S.eye(8);one=S.ones(8,1)
    c=C*one;A=S.zeros(8)
    for i in range(8):
        for j in range(i):A[i,j]=S.Symbol(f'a{i+1}{j+1}')
    beta=S.Matrix(1,8,[*S.symbols('b1:6'),0,0,0]);bp=S.Matrix(1,8,[*S.symbols('p1:6'),0,0,0])
    d=A*c;g=A*C*c;D=d[2];E=d[3];B=beta[4]*A[4,3];chi=(beta*A*A*d)[0]
    val=lambda e:(beta*e)[0]
    zero(chi-B*A[3,2]*D)
    zero((val(A*A*C*c)-u*val(A*d))*D-chi*v*(v-u))
    f=C*(C-u*I)*(C-v*I)*one
    zero(val(A*f)-B*k*(k-u)*(k-v))
    zero(val(A*(C-v*I)*d)-B*E*(k-v))
    zero(chi*(bp*A*f)[0]-(bp*A*A*d)[0]*val(A*f))
    zero(val((C-v*I)*(C-k*I)*d)-beta[4]*d[4]*(w-v)*(w-k))
    zero(val(C*(C-u*I)*(C-v*I)*(C-k*I)*one)-beta[4]*w*(w-u)*(w-v)*(w-k))
    zero(beta[4]*g[4]-v*beta[4]*d[4]-B*k*(k-v)-beta[4]*A[4,1]*u*(u-v))
    zero(val((C-k*I)*g)-beta[4]*(w-k)*g[4]-beta[2]*(v-k)*g[2])
    zero(g[2]-u*D)
    zero(val(C*(C-u*I)*(C-k*I)*(C-w*I)*one)-beta[2]*v*(v-u)*(v-k)*(v-w))
    bb=S.Matrix(1,8,S.symbols('w1:9'));F=C*(C-u*I)*(C-v*I)*(C-k*I)*one
    N5=bb[4]*F[4]*(w-x)*(w-y)*(w-z);N6=bb[5]*F[5]*(x-w)*(x-y)*(x-z)
    zero(N5-(bb*(C-x*I)*(C-y*I)*(C-z*I)*F)[0])
    zero(N6-(bb*(C-w*I)*(C-y*I)*(C-z*I)*F)[0])
    zero(N5-N6-(w-x)*(bb*(C-y*I)*(C-z*I)*F)[0])
    # Verify every reversed Newton support replacement for p8 prefixes.
    clocks=list(c);e2=I[:,1]
    for m in range(3,8):
        gam=S.Matrix(1,8,[*S.symbols(f'g1:{m+1}'),*([0]*(8-m))])
        for l in range(3,m+1):
            G=I;F=C*one;den=u
            for j in range(l,m):G=G*(C-clocks[j]*I)
            for j in range(2,l-1):F=(C-clocks[j]*I)*F;den*=u-clocks[j]
            zero(den*(gam*G*A*e2)[0]-(gam*G*A*F)[0])
    print("Symbolic support identities, all p8 prefix Newton replacements, and N5−N6: exact.")

if __name__=='__main__':
    check_parities();check_moments();check_support()
