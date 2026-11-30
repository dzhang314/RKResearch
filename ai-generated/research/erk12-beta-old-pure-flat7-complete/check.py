"""Exact small grouped census and local chronological polynomial identities."""
from itertools import product
import sympy as S

def partitions(n,lo=1):
    if n==0:
        yield ()
        return
    for a in range(lo,n+1):
        for p in partitions(n-a,a):yield (a,)+p

def pooled_counts(p):
    for a in product(*[(1,)if i==1 else (0,1)for i in p]):yield sum(a)

def census():
    d=set();l=set()
    # z counts active nonorigin physical stages at the origin. Groups use
    # raw active nonzero-clock multiplicities; b on row 1 is irrelevant.
    for z in range(4):
        for k in range(3,6-z):
            for p in partitions(k):
                for q in pooled_counts(p):
                    if q>=3:d.add((z,p,q))
        # Live rough second: its nonzero class must repeat, and a pair has
        # zero total weight by the true size-two first and square moments.
        for m in (2,3,4):
            for a in ((0,)if m==2 else (0,1)):
                for k in range(7-z-m):
                    for p in partitions(k):
                        for q in pooled_counts(p):
                            if a+q>=3:l.add((z,m,a,p,q))
    assert d=={(0,(1,1,1),3),(0,(1,1,1,1),4),(0,(1,1,1,1,1),5),
               (0,(1,1,1,2),3),(0,(1,1,1,2),4),(0,(1,1,2),3),
               (0,(1,1,3),3),(0,(1,2,2),3),
               (1,(1,1,1),3),(1,(1,1,1,1),4),(1,(1,1,2),3),(2,(1,1,1),3)}
    assert l=={(0,2,0,(1,1,1),3),(0,2,0,(1,1,1,1),4),(0,2,0,(1,1,2),3),
               (0,3,0,(1,1,1),3),(0,3,1,(1,1),2),(0,3,1,(1,1,1),3),
               (0,3,1,(1,2),2),(0,4,1,(1,1),2),
               (1,2,0,(1,1,1),3),(1,3,1,(1,1),2)}
    print('Exact exhaustive active-clock signatures:',len(d),'dead rough,',len(l),'live rough (after pooled size-two gates).')

def local():
    a,x,y,t,z,k=S.symbols('a x y t z k');Q=S.Rational
    M=S.Matrix([[a,x,y],[a*a,x*x,y*y],[0,k,y*y]])
    assert S.expand(M.det()-a*(x*(x-a)*y*y-y*(y-a)*k))==0
    assert S.expand(a*(k*(1-3*a/(2*y))*y*y-y*(y-a)*k)+a*a*k*y/2)==0
    A3=t*t*(3*y-2*t)/(3*k);A4=t*t*(t-y)/(y*y);M0=3*k/(2*y)
    assert S.cancel(M0*A3+y*A4-t*t/2)==0
    assert S.cancel(k*A3+y*y*A4-t**3/3)==0
    assert S.expand(4*A4*y**3-t**4+t*t*(t-2*y)**2)==0
    assert S.expand((z-2*y)**2-y*(3*y-2*z)-(z-y)**2)==0
    p=(z-1)*(5*z*z-5*z+1)
    assert S.gcd(p,p.subs(z,2*z))==1
    assert S.expand(S.integrate(z*(z-x)*(z-y),(z,0,y))-y**3*(2*x-y)/12)==0
    print('True B3 duplicate determinant, grade-four square collision, and four-node B4 ratio exclude all required local gates.')

if __name__=='__main__':census();local()
