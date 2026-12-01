"""Original loss-of-head factor and common diagonal resultants, then six true normalized physical stages at each diagonal-field place."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from flint import fmpz_mpoly_ctx as MP,fmpz_poly as Z,nmod_poly as NP,fq_default_ctx as Fq,fmpz_mod_poly_ctx as PC
from math import factorial
import json,os
R=Path(__file__).resolve().parent;cuts=SourceFileLoader('five',str(R.parent/'sdirk-eight-depth-eight-double-three-five-finite-diagonals/cuts.py')).load_module();op=cuts.q;K=MP.get(('g','v'));g0,v0=K.gens();places={(1,3):(89,20),(1,12):(89,59),(2,3):(83,12),(2,12):(83,35)}
def initial():
 u=Z([0,1]);b=1+2*u-u*u;k=4*u-b*(2-u);t=3*u-2;g=((3*u*(4+b)-4*b)*t-4*k*(2*u-1))*(2*k-t)-3*b*u*t*t;assert g==2*u**4*(u-2)*(u-1)**2;print('original eliminated physical first-three-feed identity 2u^4(u-2)(u-1)^2')
def proj(u):
 W=lambda w:op.central(w,g0,u,v0);L=W('NNN');D=W('NIN');a=W('NCN');b=W('NNC');F=D**2*W('NCC')-D*(a*W('NIC')+b*W('NCI'))+a*b*W('NII');P=cuts.theta(3,cuts.old.X,u);d=L.resultant(F,1).to_dict();assert all(j==0 for i,j in d);T=Z([d.get((i,0),0) for i in range(1+max(i for i,j in d))]);G=P.gcd(T);ds={h.degree():h for h,e in G.factor()[1]};ex={h.degree():e for h,e in G.factor()[1]};assert ex=={1:36 if u==1 else 54,3:2,12:1} and ds[1]==cuts.old.X and ds[3].factor()[1]==[(ds[3],1)] and ds[12].factor()[1]==[(ds[12],1)];print('u',u,'original projection degrees',P.degree(),T.degree(),'strict candidate irreducibles degrees 3 and 12');return ds,L,F

def ev(p,g,n):
 d={}
 for (i,j),a in p.to_dict().items():d[j]=(d.get(j,0)+int(a)*pow(g,i,n))%n
 return NP([d.get(j,0) for j in range(1+max(d))],n)
def solve(A,b):
 n=len(b);M=[list(q)+[e] for q,e in zip(A,b)]
 for i in range(n):
  j=next(j for j in range(i,n) if not M[j][i].is_zero());M[i],M[j]=M[j],M[i];p=M[i][i];M[i]=[a/p for a in M[i]]
  for k in range(n):
   if k!=i:p=M[k][i];M[k]=[a-p*b for a,b in zip(M[k],M[i])]
 return [r[-1] for r in M]
def measure(f,u,g,v):
 g=f(g);I=f(1);z=f(0);q0=2*g if u==1 else g;phi=op.head(g,f(u));W=lambda w:op.central(w,g,f(u),v);D=W('NIN');assert not D.is_zero();cl=[q0,W('NCN')/D,W('NNC')/D,1-g*(1+2*v),1-g*(1+v),1-g];assert all(a!=b for j,a in enumerate(cl) for b in cl[:j]);poly=[I]
 for t in cl:poly=[a-t*b for a,b in zip([z]+poly,poly+[z])]
 nod=[sum((a/(i+j+1) for i,a in enumerate(poly)),z) for j in (0,1)];assert all(not a.is_zero() for a in nod)
 rows=[]
 for j in range(6):
  def read(k):return sum(a*(40320//factorial(i+1)) for i,a in enumerate(op.spin(phi,'C'*k+'N'*(5-j),g)))/40320
  r=solve([[ci**k for ci in cl[:j+1]] for k in range(j+1)],[read(k) for k in range(j+1)]);assert not r[-1].is_zero();rows.append(r)
 N=[[]]
 for j in range(1,6):
  w=rows[j];p=rows[j-1];N.append([(p[k]-sum((w[i]*N[i][k] for i in range(k+1,j)),z))/w[-1] for k in range(j)])
 b=rows[-1];assert all(not y.is_zero() for y in b);A=[[(b[5-j]/b[5-i])*N[5-j][5-i] for j in range(i)] for i in range(6)];c=[1-y for y in reversed(cl)];assert all(sum(row,z)==t-g for row,t in zip(A,c));I6=[I]*6
 def n(w):return [sum((a*b for a,b in zip(row,w)),z) for row in A]
 def a(w):return [x+g*t for x,t in zip(n(w),w)]
 def C(w):return [t*y for t,y in zip(c,w)]
 def RR(w):return [x-y-t for x,y,t in zip(C(a(w)),a(C(w)),a(a(w)))]
 d=[x-t*t/2 for x,t in zip(a(c),c)];sq=[t*t for t in d];cols=[RR(w) for w in (I6,c,C(c),n(n(I6)))];M=list(map(list,zip(*cols)));s=solve(M[:4],sq[:4]);r=[sum((a*b for a,b in zip(s,row)),z)-y for row,y in zip(M,sq)];assert all(t.is_zero() for t in r[:4]) and all(not t.is_zero() for t in r[4:]);return cl,nod,r[4:],cols,d,b,[q[-1] for q in rows]
def enc(x):return list(map(int,x.to_list()))
def data():
 initial();res=[]
 for u in [1,2]:
  ds,L,F=proj(u)
  for dd in [3,12]:
   p,g=places[u,dd];D=NP([int(a)%p for a in ds[dd]],p);assert D.degree()==dd and not int(D(g)) and int(D.derivative()(g));a,b=ev(L,g,p),ev(F,g,p);assert a.degree()==3;G=a.gcd(b);assert G.degree()==(2 if dd==3 else 1);parts=[]
   for d,m in sorted(G.factor()[1],key=lambda s:(s[0].degree(),tuple(map(int,s[0])))):
    assert m==1
    if d.degree()==1:f=Fq(p,1);v=f(-int(d[0])*pow(int(d[1]),-1,p)%p)
    else:f=Fq(modulus=PC(p)(list(map(int,d))),var='v');v=f.gen()
    cl,nod,delta,cols,vec,weights,piv=measure(f,u,g,v);parts.append(dict(v=list(map(int,d)),cl=list(map(enc,cl)),nod=list(map(enc,nod)),delta=list(map(enc,delta)),cols=[list(map(enc,w)) for w in cols],defect=list(map(enc,vec)),weights=list(map(enc,weights)),piv=list(map(enc,piv))))
   print('u',u,'degree',dd,'p,g',p,g,'complete rear degrees',[len(h['v'])-1 for h in parts],'all poles/pivots live, two square and two nodal contradictions');res.append(dict(u=u,diagonal=list(map(int,ds[dd])),p=p,g=g,parts=parts))
 return res
if __name__=='__main__':
 j=json.dumps(data(),sort_keys=True,separators=(',',':'))+'\n';p=R/'places.json'
 if os.environ.get('RK8_EMIT')=='1':p.write_text(j)
 else:assert p.read_text()==j
