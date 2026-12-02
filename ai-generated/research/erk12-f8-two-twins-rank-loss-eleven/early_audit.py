"""Independent purely rational real entrance through the actual r row."""
from deficient import *
s,z,a=Q(2,5),Q(1,60),-Q(1,2)
u=Q(4,5);r=Q(7,10)
G,ys,_=open6(s,z)
t,b,c,_=scale(s,u,a)
assert (t,b,c)==(Q(432,373),Q(47,32),Q(674636521,233280000))
G,ys,n,k=grow(G,ys,[one,a],u,b,4)
assert (n,k)==(1,5)
G,ys,n,k=grow(G,ys,[one,a,b],t,c,5)
assert (n,k)==(0,7) and G[-1][6]==0
I=S.integrate(Y*(Y-1)*(Y-s),Y)
J=S.integrate(I,Y)
C=S.interpolate([(x,rat*J.subs(Y,x))for x,rat in zip((one,s,u),(one,a,b))],Y)
d=C.subs(Y,r)/J.subs(Y,r)
assert d==Q(8800,6517)
G,ys,n,k=grow(G,ys,[one,a,b,c],r,d,5)
assert (n,k)==(0,8)
W=wordvec(G,ys,5)
assert S.Matrix.hstack(*(v for x,(v,n) in W.items()if len(x)<=4)).rank()==9
print("rational original t and r payments via all words; ranks 5,7,8 then 9; exactly zero t←u")
