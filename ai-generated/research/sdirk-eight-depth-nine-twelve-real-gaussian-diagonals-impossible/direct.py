"""Fresh rooted/even coefficients, independent finite field quotient, 469 ordinary padded sections and actual tap control."""
from fixed import *
import literal_fourth as lf
alt=SourceFileLoader('oddBoundaryEvenLiteral',str(R/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/direct.py')).load_module()
def norm():
 j=Z([2,3,-12,4]);x=Z([1,2]);y=Z([0,1]);v=[j.resultant(sum(a*(t*x)**k for k,a in enumerate(curve())))for t in range(1,14)];return so.pos(so.S.interpolate(v,1))
def interp(ys,p):
 a=F([],p);x=F([1],p);fac=1;gi=0
 while ys:
  a+=x*(ys[0]*pow(fac,-1,p)%p);ys=[(v-u)%p for u,v in zip(ys,ys[1:])];x*=F([-gi,1],p);gi+=1;fac=fac*gi%p
 return a
def run():
 z=norm();info=json.loads((D/'controls.json').read_text());assert list(map(int,z))==info['D12'];print('independent 13 exact Gauss/cubic sections give same entire original polynomial',flush=True)
 sc=lf.ld.literal();ev=alt.literal()
 for row in info['rows']:
  p,g=row['p'],row['g'];C=MC.get(('u','v'),p);u,v=C.gens();leg=lambda x:sum(a*x**k for k,a in enumerate(curve()));x=F([0,1],p);gf=F([2,3,-12,4],p).gcd(leg(g*(1+2*x)));assert gf.degree()==1;r=-int(gf[0])*pow(int(gf[1]),-1,p)%p;assert r==row['forbidden']
  def val(arr):
   a={}
   for(i,j,k),c in arr.items():a[j,k]=(a.get((j,k),0)+int(c)*pow(g,i,p))%p
   return C.from_dict(a)
  S=val(sc);G,rr=divmod(val(ev),(u-r)**2*(v-r)**2);assert rr.is_zero()and S.degrees()==(18,18)and G.degrees()==(13,13)
  tab=[[[int(z.to_dict().get((i,j),0))for i in range(z.degrees()[0]+1)]for j in range(z.degrees()[1]+1)]for z in(S,G)];eval1=lambda v,t:sum(a*pow(t,i,p)for i,a in enumerate(v))%p;vs=[]
  for k in range(469):
   a,b=[F([eval1(w,k)for w in t],p)for t in tab];m,n=18,13;da,db=a.degree(),b.degree()
   if min(da,db)<0 or(da<m and db<n):w=0
   else:w=int(a.resultant(b))*pow(int(a[da]),n-db,p)*pow(int(b[db]),m-da,p)*(-1 if n*(m-da)%2 else 1)%p
   vs.append(w)
  raw=interp(vs,p);f=F(row['F'],p);assert raw==f and f.degree()==468;fs=f.factor()[1];killed=[]
  for ff,n in fs:
   K=so.oldf.openfield(ff,p);U=so.oldf.coord(K,ff,p);V=so.oldf.FK(K);cs=[V([so.oldf.image(K,ff,p,h)for h in t])for t in tab];assert [s.degree()for s in cs]==[18,13];h=cs[0].gcd(cs[1]);assert h.degree()==1;v0=-h[0]/h[1];w=lf.phys(K,K(g),U+v0,U*v0);assert not w.is_zero();killed.append(ff.degree())
  assert sorted(killed)==row['ds'];print('literal original matrices and rooted clock, 469 full padded integer-grid residues, both ordered physical tap wedges over every field',p,sorted(killed),flush=True)
if __name__=='__main__':run()
