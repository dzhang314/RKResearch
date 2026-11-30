from cross_seam import *
from fibers import NF
from flint import fmpq_poly as Qq
@lru_cache(None)
def clock0():
 p,Y,A,B,m,ha,hb,H,*_=head0();p0,p1=op(p,3,0),op(p,3,1);p0,p1=un(p0),un(p1);nn=(p0*p0-2*p1*p1).numer().factor()[1];out=[]
 for f,im in nn:
  E=NF(f);V=-E.mul(p0,E.iv(p1));assert E.mul(V,V)==2;t=Qq([0,1]);tz=lambda t: t%E.n
  u=tz(6+2*V-t);aa=tz(2+V);bb=tz(3+2*V);ds=[aa,bb,tz(t),u];flags=[(i,j) for j in range(4) for i in range(j) if ds[i]==ds[j]];print('fixed-clock original literal embedding',f.degree(),'v representative',V,'head collisions',flags,flush=True);out.append((f,V,flags))
 assert [z.degree() for z,_,_ in out]==[2,4] and all(not c for _,_,c in out);return out
if __name__=='__main__':clock0()
@lru_cache(None)
def regular(ix):
 p,Y,A,B,m,ha,hb,H,Ea,Et,Pa,Pt,E3,D,Ra,Rt=head0();ff,V,_=clock0()[ix];F=Qq(ff);n=ctx.from_dict({(0,k,0,0,0):a for k,a in enumerate(F.coeffs())});vv=ctx.from_dict({(0,k,0,0,0):a for k,a in enumerate(V.coeffs())});nf=NF(ff);rd=lambda z:rv(ev(rv(z),3,vv))%n;val=lambda z,h:rd(ev(z,0,h));small=lambda q:un(q);fromU=lambda q:ctx.from_dict({(0,k,0,0,0):a for k,a in enumerate(q.coeffs())});ii=lambda z:fromU(nf.iv(small(rd(z))%F));A,B,Y,H,ha,hb=map(rd,(A,B,Y,H,ha,hb));ha0=rd(ev(head0()[7],1,A));hb0=rd(ev(head0()[7],1,B));assert ha==ha0 and hb==hb0
 en=lambda v:rd(ev(v,0,Y));e0,e1=map(en,(Ea,Et));za,zb=[rd(en(E3)*en(q)-b*rd(ev(head0()[7],1,Y))) for b,q in ((e0,Pa),(e1,Pt))];assert not rd(e0*zb-e1*za)
 C=rv(y**3-3*(g+1)*y*y/2+3*(g+1)**2*y/5-(g+1)**3/20);L=rv(y**4-2*(g+1)*y**3+9*(g+1)**2*y*y/7-2*(g+1)**3*y/7+(g+1)**4/70)
 print('actual fixed seam amplitudes, selected fifth degrees, fourth graph residuals',ix,[(str(a)[:130]) for a in (ha,hb,H)],[(z.degrees()[2]) for z in (e0,e1,za,zb)],[(str(rd(z))[:100]) for z in (Ra,Rt)],flush=True)
 def tc(Q):
  z=O
  for a,b,c,h in ((A,B,s,ha),(B,s,A,hb),(s,A,B,H)):
   z=rd(z+(y-b)*(y-c)*val(Q,a)*ii((a-b)*(a-c)*h))
  return z
 assert H and ha and hb and (rd(Ra) or rd(Rt));e,z=(e0,za) if e0 else (e1,zb);TC,TL=map(tc,(C,L));FC,FL=[rd(e*val(q,Y)+z*val(t,Y)) for q,t in ((C,TC),(L,TL))];S=rd(FL*C-FC*L);T=rd(FL*TC-FC*TL);toE=lambda q:[small(op(q,2,k))%F for k in range(q.degrees()[2]+1)];eg=nf.gcd(toE(e),toE(z));rk=nf.gcd(toE(FC),toE(FL));assert len(eg)==len(rk)==1;print('original fixed seam slope & shape rank-loss heights',ix,'degrees',(len(eg)-1,len(rk)-1),'shape(S,T)',S.degrees()[:3],T.degrees()[:3],flush=True);return rd,ii,n,A,B,s,Y,C,L,S,T,eg,rk
if __name__=='__main__':
 for i in (0,1):regular(i)
