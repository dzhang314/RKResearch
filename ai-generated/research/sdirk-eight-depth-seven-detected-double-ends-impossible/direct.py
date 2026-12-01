"""Independent exact literal paired words, Vandermonde local weights, true tap equations and two-block propagation at all proof phases."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import product
from functools import lru_cache
from fractions import Fraction as Q
import json
R=Path(__file__).resolve().parent;rec=json.loads((R/'controls.json').read_text());raw=SourceFileLoader('tree',str(R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/direct.py')).load_module()
def solve(A,b,p):
 M=[[u%p for u in a]+[v%p] for a,v in zip(A,b)];n=len(M)
 for i in range(n):
  j=next(k for k in range(i,n) if M[k][i]);M[i],M[j]=M[j],M[i];v=pow(M[i][i],-1,p);M[i]=[z*v%p for z in M[i]]
  for j in range(n):
   if j!=i and M[j][i]:v=M[j][i];M[j]=[(z-v*t)%p for z,t in zip(M[j],M[i])]
 return [r[-1] for r in M]
def run(z):
 p,g,x,y=(z[k] for k in ('p','g','x','y'));iv=lambda t:pow(t%p,-1,p);gi=iv(g);rd=lambda w:raw.hor(raw.raw(w),g)%p;L=rd('AAAAAAA');assert L
 def asrow(site):
  A=(rd('AACAAAA')-site*rd('AAAAAA'))*iv(L)%p
  return [('CAA',-1),('AA',(1-site)%p),('AAA',-A)]
 def readH(row,n,k):
  # physical input normalized n^n then h^k; output signed delayed row reflected back to original scale.
  from math import comb
  return sum(comb(k,i)*(-1)**(k-i)*gi**(n+i)*c*rd('A'*n+'C'*i+t) for i in range(k+1) for t,c in row)*iv(40320)%p
 def local(site,op,bt):
  a,b=[i for i in range(p) if (i*i-2*i+bt-1)%p==0];X=(site*gi-1)%p;Z=3*X*iv(2)%p;h=[0,a,b,X,Z];assert len(set(h))==5
  row=asrow(op);bm=solve([[pow(t,i,p) for t in h] for i in range(5)],[readH(row,0,i) for i in range(5)],p)
  vals=solve([[1,1],[X,Z]],[readH(row,2,i) for i in range(2)],p);yy=[0,0,0,vals[0]*iv(bm[3])%p,vals[1]*iv(bm[4])%p];W=readH(row,3,0)*iv(bm[4])%p
  A=[[0]*5 for _ in h];A[1][0]=a;A[2][0]=b
  for j in (3,4):
   K=[[1]*j,h[:j],[t*t%p for t in h[:j]]];v=[h[j],yy[j],(h[j]*yy[j]+(W if j==4 else 0))*iv(2)%p]
   if j==4:K.append(yy[:4]);v.append(W)
   A[j][:j]=solve(K,v,p)
  d=[(1+2*t-t*t+2*Y)%p for t,Y in zip(h,yy)];assert sum(b*v*v for b,v in zip(bm,d))%p==0
  return h,A
 def target(w):
  # normalized h=(C−gI)/g, n=N/g via expansion into literal rooted words.
  n=len(w);u=0
  for bits in product([0,1],repeat=w.count('H')):
   it=iter(bits);s='';c=1
   for x in w:
    if x=='N':s+='A';c*=gi
    elif next(it):s+='C';c*=gi
    else:c=-c
   u+=c*rd(s)
  return u*iv(40320)%p
 for vs in z['results']:
  Bf,ff,N=vs['front'];Br,fr,M=vs['rear'];assert local(x,1-y,Bf)==(ff,N) and local(1-y,x,Br)==(fr,M)
  hh=[(gi-2-i)%p for i in fr];rr=vs['check'];basis=rr['pivotWords'];O=[1]*5;zero=[0]*5
  def act(w,e):
   b=e[:5];eL=e[5:10];T=[e[10+5*i:15+5*i] for i in range(5)];v=O[:];l=eL[:]
   for o in w:
    if o=='H':v=[a*t%p for a,t in zip(v,ff)];l=[a*t%p for a,t in zip(l,hh)]
    else:
     L=[(sum(T[i][j]*v[j] for j in range(5))+sum(M[j][i]*l[j] for j in range(5)))%p for i in range(5)];v=[sum(t*a for t,a in zip(r,v))%p for r in N];l=L
   return (sum(k*v for k,v in zip(b,v))+sum(l))%p
  atoms=[[int(i==j) for j in range(35)] for i in range(35)];mat=[[act(w,r) for r in atoms] for w in basis];e=solve(mat,[target(w) for w in basis],p);b=e[:10];T=e[10:];assert b==rr['b']
  assert all(act(''.join(w),e)==target(''.join(w)) for k in range(8) for w in product('HN',repeat=k))
  if Br==0:assert rr['kind']=='source' and b[0]!=0
  else:
   assert rr['kind']=='order5' and all(b[5:]);cc=[g*(1+t)%p for t in ff+hh];ac=[(g*(c+sum(n*ci for n,ci in zip(N[i],cc))))%p for i,c in enumerate(cc[:5])]
   for i,c in enumerate(cc[5:]):
    # weighted actual (Ac)_i reconstructed directly, dividing only the explicitly live late weight.
    a=(sum(T[5*i+j]*cc[j] for j in range(5))+sum(M[j][i]*b[5+j]*cc[5+j] for j in range(5)))%p
    ac.append(g*(c+a*iv(b[5+i]))%p)
   assert ac==rr['ac'] and (20*sum(t*u*u for t,u in zip(b,ac))-1)%p==rr['res']!=0
  print('literal',p,g,x,y,'normalized donor pair',Bf,Br,'all 255 linear words, selected source-weight or fifth-order contradiction')
for row in rec:run(row)
