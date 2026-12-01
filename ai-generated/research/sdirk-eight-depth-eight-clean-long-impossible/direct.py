"""Interpolate original unsimplified reads on nine distinct literal nodes. No monic-numerator code imported."""
from math import prod
from pathlib import Path
from itertools import combinations
from flint import nmod_poly as F,nmod_mat
import json
R=Path(__file__).resolve().parent;places=json.loads((R.parent/'sdirk-eight-depth-eight-clean-long-donor-collisions/controls.json').read_text())['places'];saved=json.loads((R/'controls.json').read_text())
def basis(p,x):
 T=F([0,1],p);q=prod((T-z for z in x),start=F([1],p));return [(q//(T-z))*pow(int(q.derivative()(z)),-1,p)for z in x]
def interp(p,x,w):return sum((f*t for f,t in zip(basis(p,x),w)),F([],p))
def cubat(p,x,mom):return [sum(int(a)*mom(i)for i,a in enumerate(f))%p for f in basis(p,x)]
def mat(p,g,cs,n,s,m,rs):
 iv=lambda z:pow(int(z)%p,-1,p);c=cs[-1];T=(2-4*g)%p;q=[(z-rs[0])*(z-rs[1])%p for z in cs];allz=cs+rs;bsk=m*iv(q[-1])%p
 qm=cubat(p,cs[:-1]+rs,lambda j:iv(j+1)-bsk*c**j);b=qm[:6]+[bsk]+qm[6:];t=[a*d%p for a,d in zip(b,n)];t+=cubat(p,allz[4:],lambda k:-sum(h*z**k for h,z in zip(t,allz[:4])));assert all(sum(ti*z**k for ti,z in zip(t,allz))%p==0 for k in range(5))
 dx=[prod(z-w for w in allz if w!=z)%p for z in allz];D=[b0*e%p for b0,e in zip(b,dx)];zeta=[t0*e%p for t0,e in zip(t,dx)];rr=[[D[i],D[i]*(c-allz[i]),zeta[i]]for i in (7,8)]
 p0=[(rs[1]*a-rs[0]*b0)*iv(rs[1]-rs[0])%p for a,b0 in zip(*rr)];p1=[(b0-a)*iv(rs[1]-rs[0])%p for a,b0 in zip(*rr)];be=(1+q[-1]*iv(g*g))%p
 rows=[p0,p1,[m,0,be*t[6]*q[-1]%p]];W=prod(b[i]*q[i]for i in (4,5,6))%p;qs=[]
 for k,u in ((0,0),(1,0),(0,1)):
  interpRes=lambda z:p0[2]+z*p1[2]-k*(p0[0]+z*p1[0])-u*(p0[1]+z*p1[1])
  # Exact quotient of the raw residue R-A(k+u(c-X)) by monic quadratic; no equality assumed at probes.
  vals=[(zeta[i]-D[i]*(k+u*(c-y))-interpRes(y))*iv(q[i])%p for i,y in enumerate(cs)]
  qs.append([sum(W*vals[i]*(t[i]*iv(b[i]))*iv(dx[i]*iv(q[i]))*z**j for i,z in enumerate(cs))%p for j in (0,1)])
 for j in (0,1):rows.append([(qs[1][j]-qs[0][j])%p,(qs[2][j]-qs[0][j])%p,-qs[0][j]%p])
 x=(c-cs[5])*iv(g)%p;kg=((4+be)*x-4*be)%p;dx0=(-x**3+6*x*x-3*x-4)%p;rows.append([dx0*b[5]*q[5]%p,(c-cs[5])*dx0*b[5]*q[5]%p,kg*t[5]*q[5]%p]);return rows
def main(p,v,g,cs,n,ignore):
 K=saved[str(p)];T=(2-4*g)%p;c=cs[-1];sg=(-g*g-c*c+T*c)%p;pair={}
 for a in range(p):
  b=(T-a)%p
  if a<b and a not in cs and b not in cs:pair[a*b%p]=[a,b]
 assert sg in pair
 M=7;ms=[];lists=[];zero=[]
 for m in range(1,p):
  try:hz=mat(p,g,cs,n,sg,m,pair[sg]);zz=[(hz[i][1]*hz[j][2]-hz[i][2]*hz[j][1])%p for i,j in ((0,1),(0,3),(0,4))]
  except ValueError:continue
  ss=[];fv=[]
  for s,rs in pair.items():
   try:h=mat(p,g,cs,n,s,m,rs)
   except ValueError:continue
   fv.append([int(nmod_mat([h[i]for i in ij],p).det())for ij in ((0,1,2),(0,1,5),(0,1,3),(0,2,5))]);ss.append(s)
   if len(ss)==7:break
  fs=[interp(p,ss,a)for a in zip(*fv)];assert [f.degree()for f in fs]==[4,4,5,4]
  ms.append(m);lists.append(fs);zero.append(zz)
  if len(ms)==M:break
 # Coefficients have m-degree at most six for all four determinants, even before the s⁵ cancellation.
 f=[ [interp(p,ms,[int(r[j][i])for r in lists])for i in range(len(lists[0][j]))] for j in range(4)]
 rz=[interp(p,ms,z)for z in zip(*zero)];assert [list(map(int,z))for z in rz]==K['eta0'];targ=[]
 for l in (1,2,3):
  A,B=f[0],f[l];d=len(A)-1;e=len(B)-1;xs=[];ys=[]
  # Bezout total-degree bound 24 suffices, including probe diagonals with slope drops.
  for m in range(25):
   a=[int(t(m))for t in A];b=[int(t(m))for t in B];M0=[[0]*h+a+[0]*(e-1-h)for h in range(e)]+[[0]*h+b+[0]*(d-1-h)for h in range(d)];xs.append(m);ys.append(int(nmod_mat(M0,p).det())*(-1)**(d*e))
  targ.append(interp(p,xs,ys))
 assert [list(map(int,z))for z in targ]==K['m'];assert targ[0].gcd(targ[1]).gcd(targ[2]).is_one() and rz[0].gcd(rz[1]).is_one() and rz[0].gcd(rz[2]).is_one()
 print('independent nine-node reads',p,'field probes per determinant 7x7; 25 fixed Sylvester evaluations; norm degrees',[r.degree()for r in targ],'and zero-ratio degrees',[r.degree()for r in rz],'; both charts empty')
for rec in places:main(*rec)
