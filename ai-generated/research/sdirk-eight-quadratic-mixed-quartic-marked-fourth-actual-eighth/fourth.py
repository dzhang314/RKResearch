"""Any genuine marked fourth, not assuming global coprimeness or that remaining affine and cubic shapes have no second common root."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-mixed-quartic-one-shared-fifth-hole'))
from terminal import *
@lru_cache(None)
def exact(front):
 (za,zt,Q,F,H),site,aux=rows(front);A,B,ha,hb,hs,C,L,q0,ll=aux;dg,gg=geometry(front);G=g+1;hom=lambda a:cv(rv(sum((op(src(a),2,i)*G**(4-i) for i in range(5)),O)))
 ea,et=map(hom,dg[:2]);hs=red(hs*inv0(coef(hs,2,3)));rd=lambda z:red(red(z)%hs)
 q=rd(sub(q0,1,s0));ls=rd(sub(ll,1,s0));qY=rd(sub(q,0,Y));lY=rd(sub(ls,0,Y));rr=[]
 for f,e in ((za,ea),(zt,et)):
  w=rd(f*lY+e*qY)
  for z in (A,B):
   n=w.degrees()[1];co=zz;qq=zz
   for j in range(n,0,-1):co=rd(co*z+coef(w,1,j));qq=rd(qq+co*Y**(j-1))
   assert not rd(w-qq*(Y-z));w=qq
  rr.append(w)
 qf=rd(Q);assert [w.degrees()[1] for w in [qf,*rr]]==[2,3,3];hgap=rd(sub(H,1,s0));xx=[syl(a,b,rd,coef,1) for a,b in ((qf,rr[0]),(qf,rr[1]),(rr[0],rr[1]))]+[hgap];xx=[rd(z) for z in xx]
 def norm(z):
  if z.degrees()[2]==0:p=z**3
  else:p=syl(hs,z,red,coef,2)
  pq=red(p*sub(p,4,-v0));ds=pq.to_dict();assert all(not(x or y or s or v) for x,y,s,t,v in ds);return U([ds.get((0,0,0,k,0),0) for k in range(1+pq.degrees()[3])]).numer()
 ns=[norm(z) for z in xx];ns=[w//w.content() for w in ns];assert [w.degree() for w in ns]==[192,192,360,234];gg=ns[0]
 for z in ns[1:]:gg=gg.gcd(z)
 assert gg.degree()==0 and ns[0].gcd(ns[3]).degree()==0
 print('true marked fourth, unrestricted remaining shape, original finite height norm spectra',front,[z.degree() for z in ns],gg.degree(),[(str(f)[:120],f.degree(),k) for f,k in gg.factor()[1]],flush=True);return hs,rr,xx,ns,gg
if __name__=='__main__':
 for fr in ('star','arithmetic'):exact(fr)
