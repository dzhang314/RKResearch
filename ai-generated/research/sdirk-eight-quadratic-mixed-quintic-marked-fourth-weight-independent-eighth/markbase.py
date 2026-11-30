"""Original mixed genuine quintic after deflating an ordinary marked fourth; shape is a pencil."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-mixed-quartic-marked-fourth-actual-eighth'))
from fourth import *
@lru_cache(None)
def basis(fr):
 (za,zt,Q,F,H),site,aux=rows(fr);A,B,ha,hb,hs,C,L,q0,l0=aux;dg,_=geometry(fr);G=g+1;hom=lambda a:cv(rv(sum((op(src(a),2,i)*G**(4-i) for i in range(5)),O)));ea,et=map(hom,dg[:2]);hs=red(hs*inv0(coef(hs,2,3)));rd=lambda z:red(red(z)%hs)
 def quot(f,i,a):
  W=(X,Y,s0,t0,v0)[i];rr=qq=zz
  for j in range(f.degrees()[i],0,-1):rr=rd(rr*a+coef(f,i,j));qq+=rr*W**(j-1)
  assert not rd(f-qq*(W-a));return qq
 def rem5(z):
  for k in (A,B):z=quot(z,1,k)
  return rd(z)
 q=rd(sub(q0,1,s0));lq=rd(sub(l0,1,s0));ll=rd(((B-X)*sub(L,0,A)*inv0(ha)+(X-A)*sub(L,0,B)*inv0(hb))*inv0(B-A));va=lambda z:rd(sub(z,0,Y));yl,yq,vl,vq=map(va,(L,q,ll,lq))
 ss=[rd(z) for z in (Q,za,zt,ea,et)];Q,za,zt,ea,et=ss;zg=[]
 for z,e in ((za,ea),(zt,et)):
  zg.append([rem5(rd(vl*z+e*yl)),rem5(rd(vq*z+e*yq))])
 ee=rd((Y-A)*(Y-B));ncmp=rem5(rd(yq*vl-yl*vq))
 for zz0,ee0,(fl,fc) in ((za,ea,zg[0]),(zt,et,zg[1])):
  assert not rd(yq*fl-yl*fc-ncmp*zz0) and not rd(vq*fl-vl*fc+ncmp*ee0)
 return rd,quot,hs,A,B,L,q,ll,lq,Q,za,zt,ea,et,zg,ncmp
def S(q,f,rd):
 if q.degrees()[1]>0 and f.degrees()[1]>0:return syl(q,f,rd,coef,1)
 return q**f.degrees()[1] if q.degrees()[1]==0 else f**q.degrees()[1]
def norm0(z,hs):
 q=z**3 if z.degrees()[2]==0 else syl(hs,z,red,coef,2);p=red(q*sub(q,4,-v0));ds=p.to_dict();assert all(not(i or j or k or w) for i,j,k,h,w in ds);o=U([ds.get((0,0,0,k,0),0) for k in range(1+p.degrees()[3])]).numer();return o//o.content()
def base(fr):
 rd,qq,hs,A,B,L,q,ll,lq,Q,za,zt,ea,et,zg,N=basis(fr);S0=lambda f,h:S(f,h,rd)
 for name,rows in [('two ordinary early holes',[Q,za,zt,N]),('all shape rows zero',[Q,*zg[0],*zg[1]]),('all tap slopes zero',[Q,za,zt,ea,et])]:
  m=None;degs=[]
  for i,z in enumerate(rows):
   if i==0:continue
   for j in range(i):
    f=rows[j];h=S0(f,z)
    if not h:continue
    n=norm0(h,hs);degs.append((j,i,n.degree()));m=n if m is None else m.gcd(n)
  assert m.degree()==0;print('genuine marked fourth original terminal two-hole/finite rank projections',fr,name,degs,m.degree(),flush=True)
if __name__=='__main__':
 for fr in ('star','arithmetic'):base(fr)
