"""Independent 9-weight solves, 4 signed literal moments, and separate physical-site determinants."""
from fits import build,dep
from math import prod,comb
from fractions import Fraction
from flint import nmod_poly as F,nmod_mat as Mat
lit=dep('cleanSixLiteral','sdirk-eight-depth-eight-long-ordinary-finite-diagonals','direct.py')
def sample(p,g,v,x):
 inv=lambda a:pow(int(a)%p,-1,p);one=F([1],p);z=F([0,1],p);y=3*x*inv(2)%p
 roots=[a for a in range(p)if(a*a-2*a-1)%p==0];assert len(roots)==2;a,b=roots
 fr=lit.front(g,v);rr=lit.tail(g,v);cv=lit.cuts(g,fr,5)
 C=[(0,1),(0,1),(2-g*(2+3*x),2),(1-g*(1+x),1)]
 for i,j in ((0,2),(1,3)):
  lo=lit.marked(cv,C,[i],[j]);C[i]=(1,0);C[i]=(-lo,lit.marked(cv,C,[i],[j]))
 an,ad,bn,bd=[int(q)*inv(g)%p for row in C[:2]for q in row];eta=(1+2*v-v*v)%p;kap=(4*v-eta*(2-v))%p
 if not ad*bd*eta*kap%p:return None
 cs=[g*(1+a)%p,g*(1+b)%p,g*(1+x)%p,g*(1+y)%p,(1-bn*inv(bd))%p,(1-an*inv(ad))%p]+[(1-g-k*g*v)%p for k in [2,1,0]]
 if len(set(cs))!=9:return None
 D0=prod((z-i for i in cs),start=one);D1=D0.derivative();L=sum(t*lit.rd(g,'NNNNN'+s)for s,t in rr);ss=sum(w*t*lit.rd(g,u+'NN'+s)for s,t in rr for u,w in [('NNC',1),('NNI',-g*(1+x))])
 W=[('NNC',L),('NNI',-g*(1+x)*L),('NNN',-ss)];T=[('CNN',-L),('INN',(1-g*(1+x))*L),('NNN',-ss)]
 H0=sum(w*t*lit.rd(g,u+'N'+s)for s,t in rr for u,w in W)%p;assert H0==g*bd%p
 q=prod((z-(g*(1+j*v)%p)for j in (0,1,2)),start=one);rq=sum(w*int(s)*lit.rd(g,'C'*j+'N'+u)for j,s in enumerate(q)for u,w in T)%p
 pp=prod((z-c for c in cs[:5]),start=one);M0=sum(t*int(c)*lit.rd(g,'C'*j+s)for j,c in enumerate(pp)for s,t in rr)*inv(40320)%p
 # Genuine eight ordinary moments plus the local mass calibration, solved for nine independent stage weights.
 eq=[[pow(c,k,p)for c in cs]for k in range(8)]+[[H0*int(D1(c))%p if i==5 else 0 for i,c in enumerate(cs)]]
 targs=[inv(j+1)for j in range(8)]+[-rq*M0%p];w=Mat(eq,p).solve(Mat([[u]for u in targs],p));m=[int(w[i,0])for i in range(9)]
 A=[m[i]*ad*bd*int(D1(c))%p for i,c in enumerate(cs)];last=[8,7,6];hs=[cs[i]for i in last];d2=(1+4*v-4*v*v+4*v*v*(3*v-2)*inv(kap))%p;dpr=[1,eta,d2]
 # Reconstruct the quadratic in independent monomial coordinates at the three actual signed long clocks.
 tm=Mat([[1,c,c*c%p]for c in hs],p).solve(Mat([[2*(g*v)**2*kap*A[i]*s%p]for i,s in zip(last,dpr)],p));tp=F([int(tm[i,0])for i in range(3)],p)
 zs=[a,b,x,y];f=x+(1-x*inv(4))*(x*x-2*x-1);fk=[a,b,f%p]
 if len(set(i%p for i in zs))<4:return None
 # Literal signed rho_2 table on the four sites, from four paid monomials. A zero rho_y is only a discarded control point.
 four=[]
 for k in range(4):
  val=sum(comb(k,j)*(-g)**(k-j)*t*lit.rd(g,'C'*j+'NN'+s)for j in range(k+1)for s,t in rr)*pow(g,3-k,p)%p;four.append(val)
 vec=Mat([[pow(h,k,p)for h in zs]for k in range(4)],p).solve(Mat([[t]for t in four],p));u=[int(vec[i,0])for i in range(4)]
 if u[-1]==0:return None
 n3=-sum(t*k for t,k in zip(u,fk))*inv(u[-1])%p;nd=32*sum(t*(h*h-2*h-1)*(h-x)for t,h in zip(u,zs))%p
 rows=[[int(tp(cs[i])),h*int(tp(cs[i]))%p,t*A[i]%p]for i,(h,t)in enumerate(zip(zs,[*fk,n3]))]
 ds=[int(Mat(rows[:2]+[rows[j]],p).det())*inv(b-a)%p for j in [2,3]];ds[1]=ds[1]*nd%p
 den=[(x*x-2*x-1)%p,(9*x*x-12*x-4)%p];base=g**4*v**4*eta**2*kap**2%p
 if not den[0]*den[1]*base%p:return None
 return [t*inv(d*base)%p for d,t in zip(den,ds)]
def run():
 fs,meta=build();dcts=[z.to_dict()for z in fs];scales=[Fraction(i[3])for i in meta]
 for p in (1009,1031):
  passed=0;counts=[0,0]
  for k in range(1,104):
   g=3+7*k;v=-2+3*k;x=1+11*k;r=sample(p,g,v,x)
   if r is None:continue
   for i,(d,s,k0)in enumerate(zip(dcts,scales,r)):
    bounds=[max(ind[j]for ind in d)for j in range(3)];ps=[[pow(a,h,p)for h in range(n+1)]for a,n in zip([g,v,x],bounds)]
    z=sum(int(a)*ps[0][e]*ps[1][f]*ps[2][h]for(e,f,h),a in d.items())%p
    assert z*s.numerator%p==k0*s.denominator%p,(p,g,v,x,i,z,k0);counts[i]+=(z!=0)
   passed+=1
   if passed==12:break
  assert passed==12 and all(counts);print(p,passed,'independent nine-weight and four-site signed solves; both physical site determinants matched',counts)
if __name__=='__main__':run()
