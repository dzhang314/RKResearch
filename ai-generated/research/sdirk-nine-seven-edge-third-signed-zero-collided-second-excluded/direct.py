"""Transpose-first joint projective solve and independent literal five-individual-mass systems."""
from pathlib import Path
from flint import nmod_mpoly_ctx as MC,nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,fq_default_poly_ctx as QC
from functools import reduce
from itertools import combinations
import json
here=Path(__file__).resolve().parent
def det(rows,one):
 if not rows:return one
 return sum(((-1)**j*v*det([r[:j]+r[j+1:]for r in rows[1:]],one)for j,v in enumerate(rows[0])),one-one)
def gauss(A,b,o,i):
 z=[r[:]+[h]for r,h in zip(A,b)];n=len(A)
 for k in range(n):
  s=next(j for j in range(k,n)if z[j][k]!=o);z[s],z[k]=z[k],z[s];v=z[k][k];z[k]=[a/v for a in z[k]]
  for j in range(n):
   if k!=j:b=z[j][k];z[j]=[a-b*c for a,c in zip(z[j],z[k])]
 return [r[-1]for r in z]
def actual(K,qp,up,yp,tau,pi,cap,unit):
 o,i=K(0),K(1);q=K(qp);u=K(up);v=2-u;c=3*q;y=K(yp);hs=[u,v,c,y,c];a=4*q;T=7*q+2
 def ev(f,x):return sum((a*x**j for j,a in enumerate(f)),o)
 def mul(f,g):
  z=[o]*(len(f)+len(g)-1)
  for j,a in enumerate(f):
   for k,b in enumerate(g):z[j+k]+=a*b
  return z
 def primitive(f):
  z=[o]+[v/(k+1)for k,v in enumerate(f)];z[0]=-ev(z,-i);return z
 def n(f):z=primitive(f);return [a-(f[k]if k<len(f)else o)for k,a in enumerate(z)]
 def mu(k,f):
  for _ in range(k):f=n(f)
  return ev(primitive(f),T-1)/T
 L=[[i]]
 for _ in range(4):L.append(n(L[-1]))
 lam=mu(7,[i]);E=[pi,cap,i];U=[i]
 for h in hs[:4]:U=mul(U,[-h,i])
 assert mu(4,U)==o
 Z=mul([-c,i],L[3]);n0=mu(3,Z);n1=mu(3,[o]+Z);v0=-mu(3,U);v1=-mu(3,[o]+U);J=(v1-a*v0)/(n1-a*n0);C=(v0-n0*J)/lam
 k0=[aa+bb+cc*C for aa,bb,cc in zip(U,mul([-c*J,J],L[3]),L[4])];D=mu(2,[o]+k0);Y=mu(2,[o,o]+k0);S=[tau,-Y,D];rho=mu(2,mul(S,L[4]))/lam;slope=(mu(2,mul(S,Z))-rho*n0)/(n1-a*n0);B=[rho-a*slope,slope];P0=[[o]*k+[i]for k in range(4)]+[L[3]]
 for m in map(K,(1,3,7)):
  physical=[[h**k for h in hs]for k in range(4)]+[[o,o,o,o,i/m]]
  ae=gauss(physical,[mu(3,mul(E,f))for f in P0],o,i);d=gauss(physical,[mu(2,mul(S,f))-mu(3,mul(B,f))for f in P0],o,i);r4=gauss(physical,[mu(4,f)for f in P0],o,i);out=[]
  assert r4[4]==m*lam
  for h,A,di,v4 in zip(hs,ae,d,r4):
   ee=ev(E,h);s=ev(S,h);l=7*q-h;L2=ev(L[2],l);assert all(a!=o for a in (ee,s,l,L2));r3=A/ee;r2=(ev(B,h)*r3+di)/s;b=r2/L2;md=(3*r3-(l-4)*r2+2*l*b)/4
   out.append([ee*s*L2*w for w in (4*md,4*l*md,v4-ev(L[4],l)*b,-ev(L[4],h)*b)])
  combo=[out[0],out[1],[a+b for a,b in zip(out[2],out[4])],out[3]];assert det(combo,i)==unit
def run():
 cs=json.loads((here/'controls.json').read_text())
 for ps,g in sorted(cs.items(),key=lambda z:int(z[0])):
  p=int(ps);r=MC.get(('t','e'),p);t,e=r.gens();A=[[v[2][j][0]+v[2][j][1]*t-e*(v[1][j][0]+v[1][j][1]*t)for j in range(3)]for v in g['cubic']];mm=[det(list(z),r.constant(1))for z in combinations(A,3)]
  G=reduce(lambda a,b:a.gcd(b),[f.resultant(h,'e')for f,h in combinations(mm,2)]);gt=P([int(G.to_dict().get((j,0),0))for j in range(G.degrees()[0]+1)],p)
  assert gt.degree()==12 and gt.gcd(gt.derivative()).is_one();counts=[]
  for f,w in gt.factor()[1]:
   K=FC(modulus=PC(p)(list(map(int,f))),fq_type='FQ_NMOD');Z=QC(K);o,i=K(0),K(1);tt=K(list(map(int,P([0,1],p)%f)));ee=Z.gen()
   fe=lambda a,z:sum((K(h)*z**j for j,h in enumerate(a)),o);L=[[Z([K(v[2][j][0])+tt*K(v[2][j][1]),-K(v[1][j][0])-tt*K(v[1][j][1])])for j in range(3)]for v in g['cubic']]
   H=reduce(lambda a,b:a.gcd(b),[det(list(a),Z.one()) for a in combinations(L,3)]);assert H.degree()==1;eta=-H[0]/H[1];hits=[z for z in g['eta']if fe(z['f'],eta)==o];assert len(hits)==1;h=hits[0];pi,C,unit=[fe(h[k],eta)for k in ('pi','C','unit')];assert fe(h['tau'],eta)==tt and unit!=o
   assert all(row[0](eta)+row[1](eta)*pi+row[2](eta)*C==o for row in L);actual(K,g['q'],g['u'],g['y'],tt,pi,C,unit);counts.append(f.degree())
  print('independent tau-first finite support and direct five-individual cardinal splits m=1,3,7, in every joint component',p,sorted(counts))
if __name__=='__main__':run()
