"""Independent original marked-word scalar controls, complete residue clock and ratio gcds,
Lagrange point reads and literal physical matrix / actual fifth-degree quadrature."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as P,fmpz_poly as Z
from math import prod
import json
R=Path(__file__).resolve().parent.parent
old=SourceFileLoader('K3literal',str(R/'sdirk-eight-depth-eight-double-three-five-finite-diagonals/direct.py')).load_module()
base=SourceFileLoader('covread',str(R/'sdirk-eight-depth-eight-double-first-nonzero-second/direct.py')).load_module()
def solve(A,y,p):
 n=len(A);M=[[v%p for v in z]+[t%p] for z,t in zip(A,y)]
 for i in range(n):
  j=next(j for j in range(i,n) if M[j][i]);M[i],M[j]=M[j],M[i];c=pow(M[i][i],-1,p);M[i]=[v*c%p for v in M[i]]
  for j in range(n):
   if j!=i:t=M[j][i];M[j]=[(a-t*b)%p for a,b in zip(M[j],M[i])]
 return [r[-1] for r in M]
def run(r):
 p,u,g,v=[r[k] for k in ('p','u','g','v')];iv=lambda z:pow(int(z)%p,-1,p);t=P([0,1],p);cap=Z([0,1])
 m=[(u-2)**2*(u*u-4*u+2),(u-2)*(u-1)*(u*u-3*u+1),2*u*(u-2)*(u-1)**2,6*u*u*(u-1)**2,24*u**4];gq=sum(a*q*t**j for j,(a,q)in enumerate(zip([1,-20,90,-140,70],m)));T=P(list(map(int,old.exact(3,cap,u))),p);assert gq.degree()==4 and gq.gcd(T)==P(r['gGcd'],p) and gq(g)==0
 W=lambda h,w:old.B.hist(g,u,h,w);V=W(t,'NNN');F=base.cut(g,base.tail(g,u,False),5);c=(2,1-g*(1+2*t),1);d=(3,1-g*(1+t),1);aa=F(((1,0,1),),(c,));bb=F(((1,1,0),),(c,));H=F(((1,-aa,bb),),(c,d))
 assert V.degree()==3 and V.gcd(H)==P(r['vGcd'],p) and V(v)==0
 D=W(v,'NIN')%p;cs=[g,g*(1+v)%p,g*(1+2*v)%p,(1-W(v,'NNC')*iv(D))%p,(1-W(v,'NCN')*iv(D))%p];assert cs==r['clocks'] and len(set(cs))==5
 def rhs(j,k):return sum(b*base.rawread(g,'C'*k+'N'*(5-j)+s) for s,b in base.tail(g,u,True))*iv(40320)%p
 rows=[]
 for j in range(5):
  row=[]
  for i,a in enumerate(cs[:j+1]):
   c=[1];den=1
   for m,b in enumerate(cs[:j+1]):
    if m!=i:c=[(c[k-1] if k else 0)-b*(c[k] if k<len(c) else 0) for k in range(len(c)+1)];den*=a-b
   row.append(sum(k*rhs(j,i)for i,k in enumerate(c))*iv(den)%p)
  rows.append(row+[0]*(4-j))
 assert [r[:i+1] for i,r in enumerate(rows)]==r['rows']
 # Reconstruct each genuine normalized strict *column* by solving all five supported row shift identities simultaneously.
 M=[solve(rows,[0]+[row[i]for row in rows[:4]],p) for i in range(5)];M=list(map(list,zip(*M)));assert [q[:j]for j,q in enumerate(M)]==r['taps']
 d=[(g*c+sum(a*b for a,b in zip(row,cs))-iv(2)*c*c)%p for row,c in zip(M,cs)];assert d==r['defects'] and sum(a*b*b for a,b in zip(rows[-1],d))%p==r['longSquare']!=0
 h=[0,u,2*u];be=(1+2*u-u*u)%p;ka=(4*u-be*(2-u))%p;feed=2*u*(3*u-2)*iv(ka)%p;Y=[0,0,feed*u%p];sd=[(iv(2)+t+v-iv(2)*t*t)%p for t,v in zip(h,Y)]
 assert sd==r['firstThreeDefects'] and all(sd);vals=[]
 for w in r['thirdRoots']:
  mats=[[1,1,1],[2*x*x-y-w*x for x,y in zip(h,Y)],[w*x-be*y for x,y in zip(h,sd)]]
  taps=solve(mats,[w,0,-w*(iv(2)+w-iv(2)*w*w)],p);res=(iv(2)+w+sum(a*x for a,x in zip(taps,h))-iv(2)*w*w)%p;assert res;vals.append(res)
 J=P(r['shortPair'],p);assert J.degree()==2 and len(set(r['thirdRoots']))==2 and all(J(x)==0 for x in r['thirdRoots'])
 # Independent exact Vandermonde integration for any degree-five polynomial, reflected to short physical scale.
 cc=[(1-c)%p for c in cs];ws=solve([[i**k for i in range(6)] for k in range(6)],[iv(k+1)for k in range(6)],p)
 nd=sum(x*prod(z-c for c in cc) for z,x in enumerate(ws))%p;assert nd==r['nodal']!=0
 print('literal complete place',p,'g,u,v',g,u,v,'full g and v gates; five local rows/columns; nonzero square',r['longSquare'],'nonzero short third defects',vals,'nonzero late five-node quadrature',nd)
for r in json.loads((Path(__file__).with_name('controls.json')).read_text()):run(r)
