"""One full modular fibre of the equal-opening no-rank-loss-assumed eliminant.

No random sections, interpolation, resultant grid, or numerical algebra.
"""
import ast,re,sys,os
from pathlib import Path
from itertools import product,permutations
from math import prod
from flint import nmod_poly
prime=1009
def poly(a):return nmod_poly(list(a),prime)
g=poly([3]);u=poly([0,1]);zero=poly([]);one=poly([1])
src=Path(os.environ['RK_RESEARCH_DIR']).parent/'lean/RKCert/ReviewedNative'
def eval_poly(a,x):
 v=zero
 for c in reversed(a):v=v*x+c
 return v
def table(w):
 fname=('SDIRK8MarkedCell'+w if 'N'in w else 'SDIRK8RegularWordCell'+(w or 'Empty'))+'Data.lean'
 raw=(src/fname).read_text();z={(int(i),int(j)):ast.literal_eval(q)for j,i,q in re.findall(r'^  \| (\d),(\d)=>(\[[^\n]*\])$',raw,re.M)}
 assert len(z)==16
 return sum((eval_poly(r,g)*u**(j+k)for(j,k),r in z.items()),zero)
def det3(x,y,z):
 return x[0]*(y[1]*z[2]-y[2]*z[1])-y[0]*(x[1]*z[2]-x[2]*z[1])+z[0]*(x[1]*y[2]-x[2]*y[1])
D={''.join(a):table(''.join(a))for k in range(4)for a in product('NC',repeat=k)}
def forms(a,d):
 e=('N','C','')
 def shifted(mid):
  m=[[D[x+mid+y]for x in e]for y in e];m=[m[0],[x-y for x,y in zip(m[2],m[1])],m[2]]
  return [m[0][0],m[0][1]-a*m[0][2],m[1][0]-d*m[2][0],m[1][1]-a*m[1][2]-d*m[2][1]+a*d*m[2][2]]
 mass,strict=map(shifted,('','N'))
 def pol(m,t):return m[0]*t[3]+t[0]*m[3]-m[1]*t[2]-t[1]*m[2]
 return [strict[0]*strict[3]-strict[1]*strict[2],pol(mass,strict)]
four=[forms(a,d)for a,d in[(0,0),(1,0),(0,1),(1,1)]]
r,t=[[a,b-a,c-a,d-b-c+a]for a,b,c,d in zip(*four)]
a=r[0]*t[2]-t[0]*r[2];b=g*(r[1]*t[2]+r[0]*t[3]-t[1]*r[2]-t[0]*r[3]);c=g**2*(r[1]*t[3]-t[1]*r[3])
beta=1+2*u-u*u;k=4*u-beta*(2-u);j=4*u**3-12*u*u+3*u+2;n=-beta*j;common=k*beta*n
e=2*(g*u)**2*common
def gauss(x):return 1-20*x+90*x*x-140*x**3+70*x**4
def coeff(v,rv):
 z,w,h=v;D=h-2*w+z;C=4*w-3*z-h;K=g*u;l,s=(1-g,-1)if rv else(-g,1)
 return [2*z*K*K+C*K*l+D*l*l,C*K*s+2*D*l*s,D*s*s]
pfRaw=[m*gauss(g*(1+i*u))for i,m in enumerate([common,k*n,k*k*beta])]
dfRaw=[common,common*beta,beta*n*n]
pf,df,pr,dr=coeff(pfRaw,False),coeff(dfRaw,False),coeff(pfRaw,True),coeff(dfRaw,True)
def neg(l):return [-x for x in l]
q1=-det3(neg(dr),df,pr);q2=det3(neg(dr),neg(pf),pr)
# Coefficients in full clock X; polynomial arithmetic is a deliberately small list model.
def plus(v,w):return [(v[i] if i<len(v) else zero)+(w[i] if i<len(w)else zero)for i in range(max(len(v),len(w)))]
def times(v,w):return [sum((v[i]*w[k-i]for i in range(max(0,k+1-len(w)),min(k+1,len(v)))),zero)for k in range(len(v)+len(w)-1)]
def scale(v,s):return [s*x for x in v]
def val(v,w):
 z=[]
 for t in reversed(v):z=plus([t],times(z,w)if z else [])
 return z
N=val(scale([(u-2)*(4*u*u+u-2),3*(u-1)*(u*u+3*u-2),-3*u*(u-2)*(2*u-1),(u-2)*(u-1)**2],beta),[-one,one])
V=val([(u-2)*beta*(4*u*u+u-2),u**5-6*u**4+8*u**3+8*u*u-3*u-2],[-one,one])
xg=[zero,g];L=val([one,-20*one,90*one,-140*one,70*one],xg)
P=val(pf,xg);D=val(df,xg)
R0=plus(scale(times(L,times(V,V)),e),scale(times(P,times(N,V)),-one))
R1=times(N,plus(times(D,V),scale(N,-e)))
K=plus(scale(R0,q1),scale(R1,q2))
assert len(K)==7
# Y=cX is a root of Y²+bY+ac. No division by c is made.
def timesY(x):return (-a*c*x[1],x[0]-b*x[1])
v,w=zero,zero
for i in reversed(range(7)):
 v,w=timesY((v,w));v+=K[i]*c**(6-i)
J=v*v-b*v*w+a*c*w*w
# Independent fixed (2,6) resultant over the finite polynomial ring, using FLINT's
# polynomial-free pseudo-remainder via the *three distinct* physical donor factors.
def D5(x,y):
 M=[[0]*i+x+[0]*(2-i)for i in range(3)]+[[0]*i+y+[0]*(1-i)for i in range(2)]
 return sum((-1)**sum(p[i]>p[j]for i in range(5)for j in range(i+1,5))*prod(M[i][j]for i,j in enumerate(p))for p in permutations(range(5)))
def strip(v,at):
 q=[zero]*(len(v)-1);p=v.copy()
 for t in reversed(range(len(q))):q[t]=p[t+1];p[t]+=q[t]*at
 assert not p[0];return q
kf=K
for t in (1,1+u,1+2*u):kf=strip(kf,t)
bare=[a,b,c];Lx=lambda x:a+b*x+c*x*x
assert J==c**6*D5(bare,kf)*prod(Lx(x)for x in(1,1+u,1+2*u))
S=zero
for l in range(19):
 text=(src/f'SDIRK8ValuationClockP{l:02d}.lean').read_text();data=ast.literal_eval(text.split(':=',1)[1].split('\n\nend ',1)[0].strip())
 assert len(data)+l<=19
 S+=sum((eval_poly(z,g)*(2*u)**j*u**(2*l)for j,z in enumerate(data)),zero)
assert S.degree()==36
r=J%S;d,A,B=S.xgcd(r);assert d==one and A*S+B*r==one
def codes(x):return list(map(int,x))
print('p=1009, G=3; native equal-opening full (uncancelled) modular section')
print('degrees S, L0,L1,L2, K0..K6, norm:',S.degree(),*[x.degree()for x in (a,b,c)],*[x.degree()for x in K],J.degree())
print('coeff(S,U^36)=',int(S.leading_coefficient()))
print('S=',codes(S));print('norm mod S=',codes(r));print('A=',codes(A));print('B=',codes(B))
print('A S+B (norm mod S)=1; no nonzero U/G/clock factor was removed at this section.')
print('All 37 S coefficients come from the published native tensor; the separate five-row determinant after exact three-donor division reproduce the entire raw norm, including all leading factors.')
