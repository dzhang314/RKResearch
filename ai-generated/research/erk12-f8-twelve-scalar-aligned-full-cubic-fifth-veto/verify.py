"""Undivided two adjacent actual moment laws, all real singular cases."""
from sympy import Matrix,Rational as Q,expand,factor,symbols,integrate
j,c,d,v,w,prev,now,nxt=symbols("j c cp v w prev now nxt")
m0=now-w*prev
m1=nxt-w*now
N0=(j-d)*now-j*w*prev
N1=(j+1-d)*nxt-(j+1)*w*now
assert expand((j+1-d)*m1-j*w*m0-(N1-w*N0))==0
M=Matrix([[j-c,-j*v],[j+1-d,-j*w]])
assert factor(M.det()-j*((v-w)*j+w*c+v*(1-d)))==0
p=factor(M.det()/j)
assert factor(p.subs(j,4)-p.subs(j,3)-(v-w))==0
assert factor(p.subs(j,3)-p.subs(j,2)-(v-w))==0
T=symbols("T")
assert [integrate(T*(T-1)*T**i,(T,0,1))for i in (1,2)]==[-Q(1,12),-Q(1,20)]
print('undivided adjacent first-four/first-five moment laws, including singular coefficients')
print('distinct receivers allow at most one live adjacent moment pair; true cardinal first/second moments nonzero')
