#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys

direct=sys.argv[1]=='direct'
n=0
for x,t,B,rho in product(map(Q,('-5','-2','-2/3','1/5','2/3','5/3','3','8')),
                         map(Q,('-7/3','2/5','3')),
                         map(Q,('-3','0','1/4','7')),
                         map(Q,('-2','3/5'))):
    assert x*(x-1)*(2*x-1)*(x-2)*t*rho!=0
    Rr=x**5*(2-x)/(36*(1-x)*(2*x-1))
    m1=x*x/2-6*Rr/(x*x)
    m2=x**3/3-6*Rr/x
    if direct:
        diag=(m2-m1)/(x*x-x)
        a17=rho*t*(m1-diag*x)
        d=(B-rho)*t**3*x**3/6
        a18=(t**4*rho*Rr+d*t*(x/2-diag))*6/(t**3*x**3)
        a19=t*B*(x-diag)-a17-a18
    else:
        diag=x*(x-1)/(2*(2*x-1))
        a17=t*rho*x**3/(6*(x-1))
        a18=t*((x/2-diag)*B-rho*x*x/(6*(x-1)))
        a19=t*(B*x/2-rho*x*x/6)
    assert diag==x*(x-1)/(2*(2*x-1))!=0
    assert a17==t*rho*x**3/(6*(x-1))!=0
    assert a17/(t*rho)+diag*x==m1
    assert a17/(t*rho)+diag*x*x==m2
    assert a18==t*((x/2-diag)*B-rho*x*x/(6*(x-1)))
    assert a19==t*(B*x/2-rho*x*x/6)
    assert t*B*diag+a17+a18+a19==t*B*x
    if B==0: assert a18*a19!=0
    n+=1
print(f'{n} exact signed D₂/D₃, second diagonal, physical Nd tap and terminal D₁ controls.')
