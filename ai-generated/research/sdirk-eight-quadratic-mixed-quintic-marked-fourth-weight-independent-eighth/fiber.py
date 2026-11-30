from gap import *
import itertools
from flint import fq_default_ctx as FF,fq_default_poly_ctx as PP,fmpz_mod_poly_ctx as MP
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-zero-l3-silent8-closed'))
from residue_tools import extend
def cast(P,p,ip):return P([ip(v) for v in p.coeffs()])
def det0(K,rows):
 a=[z[:] for z in rows];n=len(a);d=K(1)
 for i in range(n):
  j=next((j for j in range(i,n) if not a[j][i].is_zero()),None)
  if j is None:return K(0)
  if i!=j:a[i],a[j]=a[j],a[i];d=-d
  v=a[i][i];d*=v
  for j in range(i+1,n):
   vv=a[j][i]/v
   for k in range(i+1,n):a[j][k]-=vv*a[i][k]
 return d
def ctrl(fr,p,v,u):
 records=[];assert (v*v-2)%p==0 and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p!=0
 rd,qu,hs,A,B,L,q,ll,lq,Q,za,zt,ea,et,zg,N=basis(fr);pG=profile(fr);r=MP(p);HS0=r([sum(int(c.p)*pow(int(c.q),-1,p)*pow(v,ex[4],p) for ex,c in hs.to_dict().items() if ex[2]==i) for i in range(4)]);print('finite fourth split',fr,p,v,[f.degree() for f,e in HS0.factor()[1]],flush=True)
 assert HS0.degree()==3 and HS0.gcd(HS0.derivative()).degree()==0
 for sf,e in HS0.factor()[1]:
  K=FF(modulus=sf);P=PP(K);s=K.gen() if sf.degree()>1 else K(-int(sf[0]));x=P.gen()
  def table(z,gap=False):
   out={}
   for (a,b,c,d,n),h in z.to_dict().items():
    j=(0 if gap else a,b,d);out[j]=out.get(j,K(0))+int(h.p)*pow(int(h.q),-1,p)*s**c*pow(v,n,p)*(pow(u,a,p) if gap else 1)
   return out
  def pol_t(w):
   d=table(w,True);return P([d.get((0,0,i),K(0)) for i in range(1+w.degrees()[3])])
  g0,g1=[pol_t(z) for a,z in pG];h=g0.gcd(g1);assert g0.degree()==80 and g1.degree()==80
  rows=list(map(table,(Q,za,zt,ea,et,*zg[0],*zg[1])))+[table(a,True) for a,z in pG]
  fns=list(map(table,(L,q,ll,lq)))
  a0,b0=K(2+v),K(2-v if fr=='star' else 3+2*v)
  tot=0;unit=int((g0.leading_coefficient()*g1.leading_coefficient()).norm());assert h.degree()==64 and h.gcd(h.derivative()).degree()==0
  print('two true-chart 80-height gcd',fr,p,sf.degree(),h.degree(),[(f.degree(),m) for f,m in h.factor()[1]],flush=True)
  for f,m in h.factor()[1]:
   F,W,ip,t=extend(K,P,f);i=ip(s);a,b=ip(a0),ip(b0);gt=t+1;c=t-u;d=t-2*u;ix=W.gen()
   def evalt(row,var):
    w={}
    for (x,y,tt),val in row.items():
     assert not (x if var==1 else y);j=y if var==1 else x;w[j]=w.get(j,F(0))+ip(val)*t**tt
    return W([w.get(j,F(0)) for j in range(1+max(w,default=-1))])
   q5,za0,zt0,ea0,et0,aL,aq,tL,tq,ga,gtau=[evalt(z,1) for z in rows];fits=q5.gcd(ga).gcd(gtau)
   assert q5.degree()==2 and fits.degree()==1
   L0,q0,ll0,lq0=[evalt(z,0) for z in fns]
   for ff,j in fits.factor()[1]:
    nf,R,jp,y=extend(F,W,ff);at=lambda p,x:cast(R,p,jp)(x)
    shape=[(at(Z1,y),-at(Z0,y)) for Z0,Z1 in ((aL,aq),(tL,tq))];pr=next((k for k in shape if not(k[0].is_zero() and k[1].is_zero())),None)
    assert pr is not None and (shape[0][0]*shape[1][1]-shape[0][1]*shape[1][0]).is_zero()
    aa,bb=pr;nodes=list(map(jp,(a,b,c,t)))+[y];s0=jp(i);L2,q2,ll2,lq2=[cast(R,z,jp) for z in (L0,q0,ll0,lq0)];sf0=aa*L2+bb*q2;tf0=aa*ll2+bb*lq2
    mat=[[sf0(z)*z**j for j in range(4)]+[(z-s0)*tf0(z)**2*L2(z)] for z in nodes];dd=det0(nf,mat)
    z0=(aa if not aa.is_zero() else bb);z0*=jp(q5.leading_coefficient())*dd
    assert not z0.is_zero();unit=unit*int(z0.norm())%p;tot+=f.degree()*ff.degree()
  assert tot==64 and unit;records.append((M(list(map(int,sf.coeffs())),p),unit))
  print('complete original monic fourth/finite terminal and fifth fibers; all honest nodal determinants nonzero',fr,p,v,sf.degree(),tot,flush=True)
 assert sum(z.degree() for z,c in records)==3
 return M(list(map(int,HS0.coeffs())),p),records
if __name__=='__main__':
 for fr in ('star','arithmetic'):ctrl(fr,1031,558,316)
