"""Literal N prefix and independent full Taylor determinant in both fourth orientations at every simple residue root."""
from tangent import *
from geometry import Pair
from flint import fmpz_mod_poly_ctx as PC,fq_default_ctx as FC
from itertools import permutations,combinations
import importlib.util
sp=importlib.util.spec_from_file_location('literal_earlier_matrix',parent.parent/'sdirk-nine-seven-edge-third-double-fifth-matches-excluded/direct.py');old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old);L=old.m0
def gram_values(m,hd,t0,t1):
 hs,w,F,cols,mods,D,Y=hd;a,_=old.reads(m,hd,m.zero);b,_=old.reads(m,hd,m.one);alpha=[v-u for v,u in zip(b,a)];gs=[D*h*h-Y*h for h in hs];beta=[v-y*g for v,y,g in zip(a,alpha,gs)];features=([m.one]*7,hs,F);model=([m.one],[m.zero,m.one],m.L[3])
 if t0!=0:
  tau=t1/t0;vals=[(k+tau*u)/(tau+g)for k,u,g in zip(a,alpha,gs)];Z=[[m.mu(2,L.mul(x,y))-sum(v*r*s for v,r,s in zip(vals,xx,yy))for y,yy in zip(model,features)]for x,xx in zip(model,features)];return L.det(Z)
 # Independent geometric expansion of each individual exact W/S quotient followed by an unaltered three-by-three determinant.
 rows=[[m.zero]*5 for j in range(7)]
 for i in range(7):
  rows[i][0]=alpha[i];rows[i][1]=beta[i]
  for k in range(2,5):rows[i][k]=-gs[i]*rows[i][k-1]
 def cell(x,xx,y,yy):return [(m.mu(2,L.mul(x,y))if j==0 else m.zero)-sum(rr[j]*a*b for rr,a,b in zip(rows,xx,yy))for j in range(5)]
 Z=[[cell(x,xx,y,yy)for y,yy in zip(model,features)]for x,xx in zip(model,features)];ds=[m.zero]*5
 for arr in permutations(range(3)):
  sg=(-1)**sum(arr[i]>arr[j]for i in range(3)for j in range(i+1,3));v=L.mul(L.mul(Z[0][arr[0]],Z[1][arr[1]]),Z[2][arr[2]])
  ds=[t+sg*a for t,a in zip(ds,v)]
 assert all(x==0 for x in ds[:4]);return ds[4]
def direct(p,q,u,A,Q):
 d=json.loads(gzip.decompress((here/('fibre-'+str(p)+'.json.gz')).read_bytes()));total=[0,0]
 for co in d:
  f=P(co['f'],p);F=FC(modulus=PC(p)(co['f']),fq_type='FQ_NMOD');z=F(list(map(int,P([0,1],p)%f)));pi,cs=F(co['pi']),F(co['cs']);ls=[F(k)for k in co['lam']];es=(F(1),pi,cs);t0,t1=F(co['t0']),F(co['t1']);wt=F(co['unit']);assert wt!=0 and t0+7*t1==1
  red=lambda a:F(list(map(int,a%f)));term=lambda c:sum((e*(t0*red(a)+t1*red(b))for e,(a,b)in zip(es,c)),F(0));assert all(sum((t*term(c)for t,c in zip(ls,row)),F(0))==0 for row in A);zz=[[term(c)for c in row]for row in Q];ar=[v[:3]+[v[3]+ls[3]*v[4],v[5]+ls[3]*v[6]]for v in zz];assert all(L.det([ar[i]for i in a])==0 for a in combinations(range(6),5))
  Pair.F=F;Pair.s=-cs;Pair.v=pi;R=Pair(0,1);S=Pair(-cs)-R;m=L.Model(Pair,p,q)
  for a,b in((R,S),(S,R)):
   hd=old.prefix(m,Pair(z),a,b);v=gram_values(m,hd,Pair(t0),Pair(t1));assert v==Pair(wt)
  total[t0==0]+=f.degree()
 assert total==[404,60];print('all six signed and six quartic equations, literal eight-row N, both assignments, independent actual Gram and coefficients 0 through 4 at infinity',p,total)
if __name__=='__main__':
 for r,(A,Q)in zip(PL,dataset(False)):direct(*r,A,Q)
