from quadratic import *
def vertical(F,Y,p,v,fr,re,g,pe,k,control):
 X=Y.gen();o=F(0);one=F(1);ns=[g*e for e in pe];c9=ns[3];w=ns[4]-c9;G=1+2*w/g-(w/g)**2;assert G==k
 q=quadratic(fr,re)[0];src=rm(q,p,v);z=ev(src,(g,w,X,o),Y.zero(),p);assert not z.is_zero();
 if control is not None:control(F,Y,p,v,fr,re,g,pe,k,z)
 return z.leading_coefficient()
def fixed(fr,re,p,v,tix,control=None):
 HH=atgamma(projections(re),p,v,tix);assert HH.degree()==(15 if re=='star' else 30) and HH.gcd(HH.derivative())==1;K=physK();cnt=0;rec=[]
 for ft,j in HH.factor()[1]:
  assert j==1;E=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));W=fq_default_poly_ctx(E);x=W.gen();o=E(0);g=E.gen() if ft.degree()>1 else E(-int(ft[0]));t=1-g;K0=ev(K,[o,o,g,x,o,E(tix)],W.zero(),p);assert K0.degree()==3;lead=K0.leading_coefficient();K0=K0/lead;q=K0(t-x).gcd(K0(t-2*g+x) if re=='star' else K0(t-2*x));assert q.degree()==(2 if re=='star' else 1) and q.gcd(q.derivative()).degree()==0;wt=int((g*lead).norm())%p
  for fu,eu in factors(q):
   F,Y,jp,w=extend(E,W,fu);t0=jp(t);g0=jp(g);d=2*g0-w if re=='star' else 2*w;k=1+2*w/g0-(w/g0)**2;other=(-jp(K0[2])-(t0-w)-(t0-d))/g0;z,Z=F(tix),other;pe=[z,Z,(t0-d)/g0,(t0-w)/g0,t0/g0];assert all(i!=j for i,j in itertools.combinations(pe,2))
   unit=vertical(F,Y,p,v,fr,re,g0,pe,k,control)
   assert eu==1;wt=wt*int(unit.norm())%p;cnt+=ft.degree()*fu.degree()
  assert wt;rec.append((ft,wt))
 assert cnt==30;print('fixed cubic ordinary anchor at either nonterminal order; universal fourth polynomial nonzero',fr,re,p,v,tix,HH.degree(),cnt,flush=True);return HH/HH.leading_coefficient(),rec

