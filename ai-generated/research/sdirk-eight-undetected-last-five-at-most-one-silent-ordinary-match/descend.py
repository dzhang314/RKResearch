"""Every tilted support factor, both ordered unknown clocks and all matching assignments; true signed-terminal and fifth/sixth polynomial cross checks."""
from surface import *
from collections import Counter
def test(fr,re,p,v,la=3,control=None):
 hs0,sp=tilted(fr,re,la);G=[mod2m(q,p,v) for q in hs0];H,K=G[:2];ef,early,F0,F1,P=six(fr);qh=[rm(j,p,v) for j in (F0,F1,*ef,early[5])];out={}
 for idx,ds in exact(fr,re,la).items():
  fm=uni(mod2m(ds,p,v),p);assert fm.degree()==ds.degrees()[2];fm=fm//fm.gcd(fm.derivative());fm=fm/fm.leading_coefficient();rows=[];st=Counter()
  for ft,j in fm.factor()[1]:
   E=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q=fq_default_poly_ctx(E);x=Q.gen();o=E(0);t=E.gen() if ft.degree()>1 else E(-int(ft[0]));fd=ft.degree();take=lambda h:ev(h,(t,x,o),Q.zero(),p);h,V,gd=map(take,(H,mod2m(sp[idx],p,v),K));assert h.degree()==9 and h[9]==1;q=h.gcd(V);assert q.degree()>=1 and q.gcd(gd)==1;wt=1
   for fw,ew in factors(q):
    J,Y,jp,w=extend(E,Q,fw);tt=jp(t);gs=tt-la*w;X=Y.gen();o1=J(0);vv=lambda h0:ev(h0,(tt,w,o1),o1,p);d1,n10,n00,*pe=list(map(vv,G[2:]));ct=fw.degree()*fd;assert not (gs*d1).is_zero();wt=wt*int((gs*d1).norm())%p
    R=X**2+n10/d1*X+n00/d1
    for fu,eu in factors(R):
     F,Z,ip,zz=extend(J,Y,fu);g=ip(gs);w0=ip(w);z1=-ip(n10/d1)-zz;ps=[zz/g,z1/g]+[ip(u)/g for u in pe];a=F(2+2*v);b=F(2-2*v if fr=='star' else 3+4*v);o2=F(0);one=F(1);m=o2 if fr=='star' else F(1+6*v)/2;ha=(a-1)/2;hb=(b-1-m)/2;X0=Z.gen();Om=L.prod(Z.one(),[X0-e for e in ps]);os=[sum((Om[i]*X0**j*c**(i-1-j) for i in range(1,6) for j in range(i)),Z.zero()) for c in ps[-2:]];bw=[sum((e/(g**j*(j+1)) for j,e in enumerate(C.coeffs())),o2) for C in os];k0=1+2*w0/g-(w0/g)**2;term=bw[1]*os[0]-k0*bw[0]*os[1]
     if idx==():masks=[(0,1)]
     elif len(idx)==1:masks=[tuple(i+2 for i in range(3) if i!=idx[0])]
     else:masks=[(j,next(i+2 for i in range(3) if i not in idx)) for j in range(2)]
     for jj,kk in masks:
      un=[i for i in range(5) if i not in (jj,kk)];u0=hb*L.prod(one,[a-ps[i] for i in un])-ha*L.prod(one,[b-ps[i] for i in un])
      if not u0.is_zero():wt=wt*int(u0.norm())%p;st['other-mask']+=ct*fu.degree();continue
      for j0,k1 in ((jj,kk),(kk,jj)):
       s,y=ps[j0],ps[k1];val=lambda h:ev(h,(g,ps[0],s,y),o2,p);f0,f1,aa,bb,cc,dd,h4=map(val,qh);h0=ev(qh[-1],(g,ps[0],y,y),o2,p);nY=(y-a)*(y-b)*(y-s);ns=[a,b,s,y];rh=[ha,hb,h4,h0];rank=next((x for x in (f1*cc-f0*aa,f1*dd-f0*bb) if not x.is_zero()),None);assert rank is not None
       def valT(vh):return L.det(F,[[hh,hh*ee,hh*ee**2,term(ee)] for ee,hh in zip(ns,[ha,hb,h4,vh])])
       t0=valT(h0);t1=valT(h0+nY)-t0;live=next((x for x in (t1*f0-f1*t0,t1*cc-aa*t0,t1*dd-bb*t0) if not x.is_zero()),None)
       if live is not None:wt=wt*int(live.norm())%p;st['individual-terminal-cross']+=ct*fu.degree()
       else:st['terminal-not-independent']+=ct*fu.degree()
       if control is not None:control(F,Z,p,v,fr,re,ps,g,w0,ns,rh,k0,(f0,f1,aa,bb,cc,dd,t0,t1),term)
       wt=wt*int(rank.norm())%p;st['necessary-fifth-sixth-cross']+=ct*fu.degree()
   assert wt;rows.append((ft,wt))
  out[idx]=(fm,rows);print('two matched later clocks; raw physical ranked placements, including both missing orders',la,fr,re,p,v,idx,'true grade',ds.degrees()[2], 'finite support',fm.degree(),sorted(st.items()),flush=True)
 return out
