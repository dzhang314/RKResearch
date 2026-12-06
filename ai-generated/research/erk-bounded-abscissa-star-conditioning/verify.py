from fractions import Fraction as F
A=[[0,0,0,0],[F(1,3),0,0,0],[-F(1,3),1,0,0],[1,-1,1,0]]
b=[F(1,8),F(3,8),F(3,8),F(1,8)]
c=[sum(r) for r in A]
for n,k,m in [(2,F(3),F(1,4)),(3,F(11,2),F(5,24)),(4,F(25,3),F(13,72))]:
    assert n*sum(w*x**(n-1) for w,x in zip(b,c))==1
    grad=[n*w*x**(n-1) for w,x in zip(b,c)]+[n*(n-1)*w*a*x**(n-2) for w,x,r in zip(b,c,A) for a in r]
    assert sum(grad)==n and sum(map(abs,grad))==k
    assert sum(w*(-a)*x**(n-2) for w,x,r in zip(b,c,A) for a in r if a<0)==m
    print(n,k,m)
