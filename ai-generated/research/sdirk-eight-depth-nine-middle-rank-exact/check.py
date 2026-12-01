from fractions import Fraction as F
from itertools import product
def mul(A,B):return [[sum(x*y for x,y in zip(r,c))for c in zip(*B)]for r in A]
def det(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def mix(A,T):return A[0][0]*T[1][1]+T[0][0]*A[1][1]-T[0][1]*A[1][0]-A[0][1]*T[1][0]
for g,u in product([F(-3,4),F(5,9)],[1,2]):
 z=[2*g*g*u*u*(u-1),-2*g*u*(2*u-1)*(u-2),(u-1)**2*(u-2)]
 t=3-u;q=t*g
 for j in range(4):
  assert (g*t-q)*(z[j]if j<len(z)else 0)+(z[j-1]*(1-F(t,j))if j else 0)==0
for e,f,c,d in product([-1,0,1],[-1,0,1],[2,3],[2,5]):
 E=[[2,3],[7,F(21,2)+e]];O=[[2,5],[3+f,F(15,2)]];N=[[0,0],[4,0]]
 B=mul(O,E);K=mul(O,mul([[c,0],[0,d]],E));T=mul(O,mul(N,E));rho=F(T[0][1],T[0][0]);assert rho==F(3,2) and (B[0][1]-rho*B[0][0]==0)==(det(E)==0)
 assert det(T)==mix(B,T)==mix(K,T)==0 and (det(B)!=0)==(e!=0 and f!=0)
print('two vertical monomial controls and 36 exact carrier fixtures, both singular directions and coincident clocks included')
