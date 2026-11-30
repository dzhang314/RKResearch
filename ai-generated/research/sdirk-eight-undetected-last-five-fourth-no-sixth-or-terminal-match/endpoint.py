"""Do not split the reverse-star quadratic to evaluate the true selected-ninth cardinal."""
from mark import *
def evaluate(fr,re,p,v,pos,control=None):
 H=mod2m(trans(projections(re)),p,v);h=mod2m(mark(fr,pos),p,v);u=uni(H.resultant(h,1),p);bound=H.degrees()[0]*h.degrees()[1]+H.degrees()[1]*h.degrees()[0]
 assert bound=={("sixth","star"):207,("sixth","arithmetic"):414,("last","star"):234,("last","arithmetic"):468}[pos,re] and u.degree()==bound and u.gcd(u.derivative())==1
 ef,early,F0,F1,P=six(fr);rec=[];cnt=Counter()
 for ft,ee in u.factor()[1]:
  assert ee==1;F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Y0=fq_default_poly_ctx(F);X=Y0.gen();o=F(0);one=F(1);g=F.gen() if ft.degree()>1 else F(-int(ft[0]));assert not g.is_zero()
  za,zb=[ev(q,(g,X,o),Y0.zero(),p) for q in (H,h)];lead=next(q.leading_coefficient() for q,m in ((za,H),(zb,h)) if q.degree()==m.degrees()[1]);zg=za.gcd(zb);assert zg.degree()==1;z=-zg[0]/zg[1];theta=(1-g)/g;s=z if pos=='sixth' else theta
  get=lambda m,t=s,y=o:ev(rm(m,p,v),(g,z,t,y),t*0+y*0,p)
  f0,f1=get(F0),get(F1);assert not f1.is_zero();rho=-f0/f1;forms=[get(a,s,X)+rho*get(e,s,X) for a,e in ((ef[2],ef[0]),(ef[3],ef[1]))];gg=forms[0].gcd(forms[1]);assert max(f.degree() for f in forms)==1 and gg.degree()==1;y=-gg[0]/gg[1]
  a,b,m,ha,hb,hs,piv,ra,rt=map(get,early);h5=get(early[5],y)+(y-a)*(y-b)*(y-s)*rho;ns=[a,b,s,y];hm=[ha,hb,hs,h5]
  KP=physK();K=ev(KP,(o,o,g,X,o,z),Y0.zero(),p);assert K.degree()==3;lc=K[3];K=K/lc;tail=1-g;Om=(X-z)*(X-theta)*K(g*X)/g**3;q=K(tail-X).gcd(K(tail-2*g+X) if re=='star' else K(tail-2*X));assert q.degree()==(2 if re=='star' else 1)
  assert Om.gcd(Om.derivative())==1 and q.gcd(q.derivative())==1 and all(not b0.is_zero() for b0 in hm+[piv])
  cf=[]
  for j in range(4):
   oth=[i for i in range(4) if i!=j];w=L.prod(one,[hm[i] for i in oth]+[ns[b0]-ns[a0] for a0,b0 in itertools.combinations(oth,2)]);cf.append((-1)**(j+3)*w)
  D=[sum((c*t**j for c,t in zip(cf,ns)),o) for j in range(6)];cur=sum((D[j]*Om[j] for j in range(6)),o);assert not cur.is_zero();I=[1/(g**j*(j+1)) for j in range(5)]
  def star(vals):return sum((Om[i]*vals[j]*X**(i-1-j) for i in range(1,6) for j in range(i)),Y0.zero())
  BS,DS=star(I),star(D);k=1+2*X/g-(X/g)**2;T=BS(theta)*DS((tail-X)/g)-k*BS((tail-X)/g)*DS(theta);qr=T%q;assert q.gcd(qr)==1 and q.gcd(k)==1
  normT=qr[0] if q.degree()==1 else (qr[0]**2-qr[0]*qr[1]*q[1]+qr[1]**2*q[0]);assert not normT.is_zero()
  if control is not None:control(F,Y0,fr,re,p,v,g,z,s,y,rho,ns,hm,Om,q,cur,T)
  wt=g*f1*lead*next(f[1] for f in forms if f.degree()==1)*piv*lc*cur*normT;rec.append((ft,int(wt.norm())%p));cnt[ft.degree()]+=1
 print('degree-exact fixed physical fourth-ordinary match; both independent residues unit',fr,re,p,v,pos,'gamma',u.degree(),'irreducibles',sorted(cnt.items()),flush=True);return u/u.leading_coefficient(),rec
