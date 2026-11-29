"""Rigorous interval minors for the specific fixed first-12 and first-16 obstructions."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'../erk11-fifteen-aligned-pair'))
from guards import Q, U, cert, profiles, rank, low
from extend import route
from fractions import Fraction as F
A,b,theta=cert(); c=[sum(a,Q(0)) for a in A];v=c[-1]
r4=[z-b[3][-1]*u for z,u in zip(b[3],theta)]
ra=[sum((r4[i]*A[i][j] for i in range(j+1,14)),Q(0)) for j in range(14)]
lam=[x*(y-v)for x,y in zip(theta,c)]
D=[x*(Q(1)-y)-Q(5)*z for x,y,z in zip(r4,c,ra)]
m=lam[9]*D[11]-lam[11]*D[9]
assert F(m.lo,U)>F(-6128,100000) and F(m.hi,U)<F(-6127,100000)
T,S,R=profiles(A[:12],6);chosen=rank(R,10,list(range(len(R))))
assert chosen==[0,1,3,7,2,36,16,5,25,27]
print('first12 grade6 rank >=10 on columns',chosen,'; two independent null rows: coordinates 10,12 determinant in (-0.06128,-0.06127).')
A15,b15,A16,b16=route(A,b,theta,Q)
T,S,R=profiles(A16,10); c=[sum(a,Q(0))for a in A16]
ix=rank(R,16,list(range(len(T))))
assert ix==[0,1,3,7,2,36,16,84,56,485,1204,6,199,771,1089,1137]
ids=[i for i,t in enumerate(T)if S[i]<=8 and all(S[j]<=3 for j in t)]
delta=[[R[i][j]-c[j]**(S[i]-1)for j in range(1,7)]for i in ids]
rough=rank(delta,6,ids)
assert rough==[3,7,11,64,63,112]
assert b16[-1].nonzero() and b[0][-2].nonzero()
print('first16 grade10 full rank:',ix,'; forcing all six rough output masses to vanish:',rough)
print('nonzero endpoint masses in original scalar q1 and the unique first16 ell1 certified.')
