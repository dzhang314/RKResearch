"""Exact arithmetic side checks for the real construction; no tolerances."""
import sympy as s
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-released-five-fourth-hole'))
from hole import shape,rows,size,T6,co,pe,Q,J
x,u,v,a,h,S,e2,j1=s.symbols('x u v a h S e2 j1')
z=1-u;A=-(h+3*z)/(2*z*h);w=-h/(4*h+3*z)
g=h+1-v;B1=lambda t:(1+2*t)/3;B2=lambda t:(1+2*t+3*t*t)/6
D1=A*(1-B1(u))-1;D2=A*(1-B2(u))-g-1-v
D3=g/4+Q(1,6)+(v+u)/4
assert s.cancel(D1*w-Q(1,3))==s.cancel(D2*w-D3)==0
M1=h+1-S;M0=A*j1-1-M1
C=M0-e2+S*(h+1)
k=C-(h+1)*v-g*a
m2=M0-(v+a)*M1+v*a-e2+S*(g-a)
assert s.cancel(k-m2)==0
B=A*(1-v)-1
n=1+2*h/3-u
assert s.expand(n-(B1(v)+2*g/3-u))==0
Q2=B2(v)+k/2+g*(Q(1,3)+(v+a)/2)
assert s.cancel(Q2-(2*h+3+3*C)/6)==0
assert s.cancel(k+g*(1+a)-(C+h+1-(h+2)*v))==0
pq=C-(h+1)*v;dd=g-pq
aa=(g*(2*dd+3*pq)-2*dd*B)/(3*g*g-2*dd*B)
assert s.cancel(((1-a)*g-k)-dd)==0
# Linear residue for a, without expanding the large rational denominator.
T=2*dd*B*(1-a)-g*(2*dd+3*k)
assert s.cancel(T-(3*g*g-2*dd*B)*(a-aa))==0
E=Q(1,2);AA=[[Q(a)*E for a in row.split()]for row in rows]
FF=shape(AA,T6);cc=[sum(row)for row in AA]
DD=s.Matrix([[f[i]-cc[i]**(size(t)-1)for i in range(1,7)]for t,f in FF.items()])
om,=DD.nullspace()
assert sum(a*c*pe(J,c)for a,c in zip(om,cc[1:],strict=True))==Q(1,88)
H=E*pe(J,E)
m=[E**j-88*H*sum(a*c**j for a,c in zip(om,cc[1:],strict=True))for j in range(6)]
assert m==[Q(a)for a in ['-413/132','-7/11','-17/132','-3/176','1/176','1/132']]
print('Exact cross moment, linearized tail constraints and literal old B6 moment functional verified.')
