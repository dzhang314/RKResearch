"""Original insufficient full fifth shape, independently separated at its first recipient."""
from fractions import Fraction as F
from bound import fixture,B
from exact import evs
from model import dot
x=fixture()
Y=x['Y'];g=x['gg'];M=x['M'];tap=x['taps']
for j,(a,b) in enumerate(((-862,-860),(-1607,-1604),(-1199,-1196)),5):
    n=lambda y:y**5/5 if j==5 else B(0)
    known=[-n(B(1))]+[g[i]*(dot(M[j],tap[i])-n(Y[i+1]))for i in range(4)]
    z=g[4]*(dot(M[j],tap[4])-n(Y[5]))-evs(Y[:5],known,Y[5])
    assert B(F(a,1000))<z<B(F(b,1000))
    print('Original fifth receiver, true weighted extrapolation residual',j,z.v.str(24,True))
v=x['T'][7]
P=(1-v)*(B(F(1,2))-v)*(B(F(3,2))-2*v)
Q0=(264*v**3-330*v*v+85*v-3)/14
assert P*4/3-B(F(827,1875))*Q0==0
print('Unchanged full matched high read for the actual penultimate scalar; three independent full-degree-five gates fail here')
